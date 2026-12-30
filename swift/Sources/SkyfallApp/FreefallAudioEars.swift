import AVFoundation
import CoreMedia
import Foundation
import ScreenCaptureKit
import SkyfallSession

// ---------------------------------------------------------------------------
// FreefallAudioEars — Mac M5 native ScreenCaptureKit system audio tap (0 VRAM)
//   Captures 2..12 s of live speaker output (16 kHz mono 16-bit PCM WAV) so
//   Gemma 4's native <|audio|> encoder can actually hear YouTube, Music, or
//   dead silence when an app needs a subscription.
// ---------------------------------------------------------------------------

final class AudioSampleCollector: NSObject, SCStreamOutput, @unchecked Sendable {
    private let lock = NSLock()
    private var pcmSamples: [Int16] = []

    func snapshotSamples() -> [Int16] {
        lock.lock()
        defer { lock.unlock() }
        return pcmSamples
    }

    func stream(_ stream: SCStream, didOutputSampleBuffer sampleBuffer: CMSampleBuffer, of type: SCStreamOutputType) {
        guard type == .audio, sampleBuffer.isValid else { return }
        guard let description = CMSampleBufferGetFormatDescription(sampleBuffer),
              let basicDescPtr = CMAudioFormatDescriptionGetStreamBasicDescription(description) else {
            return
        }
        let basicDesc = basicDescPtr.pointee
        var bufferListSize = 0
        CMSampleBufferGetAudioBufferListWithRetainedBlockBuffer(
            sampleBuffer,
            bufferListSizeNeededOut: &bufferListSize,
            bufferListOut: nil,
            bufferListSize: 0,
            blockBufferAllocator: nil,
            blockBufferMemoryAllocator: nil,
            flags: 0,
            blockBufferOut: nil
        )
        guard bufferListSize > 0 else { return }
        let rawList = UnsafeMutableRawPointer.allocate(byteCount: bufferListSize, alignment: MemoryLayout<AudioBufferList>.alignment)
        defer { rawList.deallocate() }
        let audioBufferList = rawList.assumingMemoryBound(to: AudioBufferList.self)
        var blockBuffer: CMBlockBuffer?
        let status = CMSampleBufferGetAudioBufferListWithRetainedBlockBuffer(
            sampleBuffer,
            bufferListSizeNeededOut: nil,
            bufferListOut: audioBufferList,
            bufferListSize: bufferListSize,
            blockBufferAllocator: nil,
            blockBufferMemoryAllocator: nil,
            flags: kCMSampleBufferFlag_AudioBufferList_Assure16ByteAlignment,
            blockBufferOut: &blockBuffer
        )
        guard status == noErr else { return }

        let buffers = UnsafeMutableAudioBufferListPointer(audioBufferList)
        guard let firstBuffer = buffers.first, let dataPtr = firstBuffer.mData else { return }
        let isFloat = (basicDesc.mFormatFlags & kAudioFormatFlagIsFloat) != 0
        let channels = max(1, Int(basicDesc.mChannelsPerFrame))
        let isNonInterleaved = (basicDesc.mFormatFlags & kAudioFormatFlagIsNonInterleaved) != 0

        var extracted: [Int16] = []
        if isFloat && basicDesc.mBitsPerChannel == 32 {
            let byteCount = Int(firstBuffer.mDataByteSize)
            let sampleCount = byteCount / MemoryLayout<Float>.size
            let stride = isNonInterleaved ? 1 : channels
            let floatPtr = dataPtr.assumingMemoryBound(to: Float.self)
            extracted.reserveCapacity(sampleCount / stride)
            var index = 0
            while index < sampleCount {
                let sample = max(-1.0, min(1.0, floatPtr[index]))
                extracted.append(Int16(sample * 32767.0))
                index += stride
            }
        } else if !isFloat && basicDesc.mBitsPerChannel == 16 {
            let byteCount = Int(firstBuffer.mDataByteSize)
            let sampleCount = byteCount / MemoryLayout<Int16>.size
            let stride = isNonInterleaved ? 1 : channels
            let intPtr = dataPtr.assumingMemoryBound(to: Int16.self)
            extracted.reserveCapacity(sampleCount / stride)
            var index = 0
            while index < sampleCount {
                extracted.append(intPtr[index])
                index += stride
            }
        }

        if !extracted.isEmpty {
            lock.lock()
            pcmSamples.append(contentsOf: extracted)
            lock.unlock()
        }
    }
}

final class FreefallAudioEars: @unchecked Sendable {
    static let shared = FreefallAudioEars()
    private let sampleRate = 16000
    private let queue = DispatchQueue(label: "com.freefall.audio.ears")

    func captureSystemAudio(duration: Double, outputPath: String?) async -> AgentReply {
        let clampedDuration = max(2.0, min(12.0, duration))
        let destinationPath = (outputPath?.trimmingCharacters(in: .whitespacesAndNewlines)).flatMap {
            $0.isEmpty ? nil : $0
        } ?? "/tmp/freefall_live_ears.wav"

        do {
            let content = try await SCShareableContent.excludingDesktopWindows(false, onScreenWindowsOnly: true)
            guard let display = content.displays.first else {
                return AgentReply("No display available for system audio capture.", isError: true)
            }
            let filter = SCContentFilter(display: display, excludingWindows: [])
            let config = SCStreamConfiguration()
            config.capturesAudio = true
            config.excludesCurrentProcessAudio = true
            config.sampleRate = sampleRate
            config.channelCount = 1
            config.width = 64
            config.height = 64
            config.minimumFrameInterval = CMTime(value: 1, timescale: 1)

            let stream = SCStream(filter: filter, configuration: config, delegate: nil)
            let collector = AudioSampleCollector()
            try stream.addStreamOutput(collector, type: .audio, sampleHandlerQueue: queue)
            try await stream.startCapture()
            try await Task.sleep(for: .milliseconds(Int(clampedDuration * 1000.0)))
            try await stream.stopCapture()

            let samples = collector.snapshotSamples()
            var sumSq = 0.0
            var peak = 0.0
            for sample in samples {
                let norm = Double(sample) / 32768.0
                sumSq += norm * norm
                let absVal = abs(norm)
                if absVal > peak {
                    peak = absVal
                }
            }
            let rms = samples.isEmpty ? 0.0 : sqrt(sumSq / Double(samples.count))
            let actualSec = Double(samples.count) / Double(sampleRate)
            let wavData = Self.encodeMonoWav(samples: samples, sampleRate: sampleRate)
            let destUrl = URL(fileURLWithPath: destinationPath)
            try FileManager.default.createDirectory(
                at: destUrl.deletingLastPathComponent(),
                withIntermediateDirectories: true
            )
            try wavData.write(to: destUrl, options: .atomic)

            let payload: [String: Any] = [
                "path": destinationPath,
                "durationSec": (actualSec * 100.0).rounded() / 100.0,
                "sampleRate": sampleRate,
                "samples": samples.count,
                "rms": (rms * 10000.0).rounded() / 10000.0,
                "peak": (peak * 10000.0).rounded() / 10000.0,
                "silent": rms < 0.002,
            ]
            let jsonData = try JSONSerialization.data(withJSONObject: payload, options: [])
            return AgentReply(String(decoding: jsonData, as: UTF8.self))
        } catch {
            return AgentReply("capture_audio error: \(error.localizedDescription)", isError: true)
        }
    }

    private static func encodeMonoWav(samples: [Int16], sampleRate: Int) -> Data {
        let dataBytes = samples.count * 2
        let riffChunkSize = 36 + dataBytes
        var data = Data(capacity: 44 + dataBytes)
        func appendLE<T: FixedWidthInteger>(_ value: T) {
            var little = value.littleEndian
            withUnsafeBytes(of: &little) { data.append(contentsOf: $0) }
        }
        data.append(contentsOf: Array("RIFF".utf8))
        appendLE(UInt32(riffChunkSize))
        data.append(contentsOf: Array("WAVEfmt ".utf8))
        appendLE(UInt32(16))
        appendLE(UInt16(1))
        appendLE(UInt16(1))
        appendLE(UInt32(sampleRate))
        appendLE(UInt32(sampleRate * 2))
        appendLE(UInt16(2))
        appendLE(UInt16(16))
        data.append(contentsOf: Array("data".utf8))
        appendLE(UInt32(dataBytes))
        samples.withUnsafeBufferPointer { bufferPtr in
            if let baseAddr = bufferPtr.baseAddress {
                data.append(UnsafeBufferPointer(
                    start: UnsafeRawPointer(baseAddr).assumingMemoryBound(to: UInt8.self),
                    count: dataBytes
                ))
            }
        }
        return data
    }
}
