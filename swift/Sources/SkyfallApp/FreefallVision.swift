import AppKit
import ApplicationServices
import CoreGraphics
import CoreML
import Foundation
import ImageIO
import ScreenCaptureKit
import SkyfallSession
import UniformTypeIdentifiers
import Vision

// ---------------------------------------------------------------------------
// FreefallVision — Mac M5 native 4-layer visual grounding (0 PC VRAM)
//   - ScreenCaptureKit excluding Freefall's own HUD / orange pill windows
//   - Single coordinate system: normalized [0,1] top-left of active window
//   - Priority merge: CDP > AX > Apple Vision OCR > CoreML OmniParser YOLO
//   - Perceptual dHash + 8x8 tile MSE visual state-delta
//   - RegionFocus 400x400 -> 800x800 zoom + GUI-Cursor red click dot
//   - Full 1x logical CGEvent mouse primitives (privateState + tagged)
// ---------------------------------------------------------------------------

struct VisionBox: Codable, Sendable {
    var mark: Int
    var source: String
    var label: String
    var zone: String
    var x: Double
    var y: Double
    var w: Double
    var h: Double
    var cx: Double
    var cy: Double
}

struct VisionResultMeta: Codable, Sendable {
    var app: String
    var windowTitle: String
    var winX: Double
    var winY: Double
    var winW: Double
    var winH: Double
    var imgW: Int
    var imgH: Int
    var boxes: [VisionBox]
    var visualChanged: Bool
    var visualDiffPct: Double
    var visualDiffZone: [Double]
    var dhash: String
    var zoomActive: Bool
    var zoomRect: [Double]
    var captureMs: Int
    var axMs: Int
    var ocrMs: Int
    var yoloMs: Int
    var totalMs: Int
    var yoloLoaded: Bool
}

@MainActor
final class FreefallVisionEngine {
    static let shared = FreefallVisionEngine()

    private let syntheticSource = CGEventSource(stateID: .privateState)
    private var visionModel: VNCoreMLModel?
    private var yoloLoaded = false
    private var warmedUp = false

    private(set) var lastWinFrame = CGRect(x: 0, y: 0, width: 1470, height: 956)
    private var lastAppKey = ""
    private var lastGray32: [UInt8] = []
    private var lastDhash: UInt64 = 0

    private let browserNoiseTokens: [String] = [
        "view site information", "adguard", "proton pass", "chrome remote desktop",
        "chatgpt", "reading mode", "bookmark this tab",
        "search icon", "ai mode button", "address and search bar", "vertical tab strip",
        "collapse tabs", "tab groups", "tab search", "customize chrome",
        "customize and control google chrome", "skip to content",
        "this button also has an action to zoom", "more actions for",
        "add shortcut", "show less"
    ]

    private init() {}

    nonisolated static func focusedSelectedText(maxChars: Int = 240) -> String? {
        let systemWide = AXUIElementCreateSystemWide()
        var focusedRef: CFTypeRef?
        guard AXUIElementCopyAttributeValue(systemWide, kAXFocusedUIElementAttribute as CFString, &focusedRef) == .success,
              let focused = focusedRef else {
            return nil
        }
        var selectedRef: CFTypeRef?
        guard AXUIElementCopyAttributeValue(focused as! AXUIElement, kAXSelectedTextAttribute as CFString, &selectedRef) == .success,
              let raw = selectedRef as? String else {
            return nil
        }
        let cleaned = raw.trimmingCharacters(in: .whitespacesAndNewlines)
        guard !cleaned.isEmpty else { return nil }
        if cleaned.count <= maxChars { return cleaned }
        return String(cleaned.prefix(maxChars)) + "..."
    }

    func warmUp() {
        guard !warmedUp else { return }
        warmedUp = true
        // Warm Apple Vision OCR on a tiny 64x64 image to avoid cold E5RT compile stalls.
        if let ctx = CGContext(
            data: nil, width: 64, height: 64, bitsPerComponent: 8, bytesPerRow: 256,
            space: CGColorSpaceCreateDeviceRGB(), bitmapInfo: CGImageAlphaInfo.premultipliedLast.rawValue
        ) {
            ctx.setFillColor(CGColor.white)
            ctx.fill(CGRect(x: 0, y: 0, width: 64, height: 64))
            if let tinyImage = ctx.makeImage() {
                let request = VNRecognizeTextRequest()
                request.recognitionLevel = .accurate
                request.usesLanguageCorrection = true
                request.recognitionLanguages = ["en-US"]
                let handler = VNImageRequestHandler(cgImage: tinyImage, options: [:])
                try? handler.perform([request])
            }
        }
        loadYoloModelIfPresent()
    }

    private func loadYoloModelIfPresent() {
        let cacheDir = FileManager.default.homeDirectoryForCurrentUser.appendingPathComponent(".cache/freefall")
        let compiledURL = cacheDir.appendingPathComponent("icon_detect.mlmodelc")
        let packageURL = cacheDir.appendingPathComponent("icon_detect.mlpackage")
        let config = MLModelConfiguration()
        config.computeUnits = .all

        if FileManager.default.fileExists(atPath: compiledURL.path) {
            if let mlModel = try? MLModel(contentsOf: compiledURL, configuration: config),
               let vnModel = try? VNCoreMLModel(for: mlModel) {
                self.visionModel = vnModel
                self.yoloLoaded = true
                return
            }
        }
        guard FileManager.default.fileExists(atPath: packageURL.path) else { return }
        if let tempCompiled = try? MLModel.compileModel(at: packageURL) {
            try? FileManager.default.removeItem(at: compiledURL)
            try? FileManager.default.copyItem(at: tempCompiled, to: compiledURL)
            let loadTarget = FileManager.default.fileExists(atPath: compiledURL.path) ? compiledURL : tempCompiled
            if let mlModel = try? MLModel(contentsOf: loadTarget, configuration: config),
               let vnModel = try? VNCoreMLModel(for: mlModel) {
                self.visionModel = vnModel
                self.yoloLoaded = true
            }
        }
    }

    private func tagSynthetic(_ event: CGEvent?) {
        event?.setIntegerValueField(.eventSourceUserData, value: SKYFALL_EVENT_TAG)
    }

    private func activeAppInfo() -> (pid: pid_t, name: String) {
        if let front = NSWorkspace.shared.frontmostApplication, front.processIdentifier != getpid() {
            return (front.processIdentifier, front.localizedName ?? "App")
        }
        let fallback = NSWorkspace.shared.runningApplications.first {
            $0.activationPolicy == .regular && $0.processIdentifier != getpid() && !$0.isHidden
        }
        return (fallback?.processIdentifier ?? 0, fallback?.localizedName ?? "Desktop")
    }

    private func axWindowInfo(pid: pid_t) -> (frame: CGRect?, title: String) {
        guard pid > 0 else { return (nil, "") }
        let appElem = AXUIElementCreateApplication(pid)
        var winRef: CFTypeRef?
        if AXUIElementCopyAttributeValue(appElem, kAXFocusedWindowAttribute as CFString, &winRef) != .success {
            _ = AXUIElementCopyAttributeValue(appElem, kAXMainWindowAttribute as CFString, &winRef)
        }
        guard let rootWin = winRef else { return (nil, "") }
        let axWin = rootWin as! AXUIElement
        let title = stringAttr(axWin, kAXTitleAttribute as CFString)
        return (rectAttr(axWin), title)
    }

    private func captureViaOhSnap(winFrame: CGRect, maxLongEdge: Double, hud: FreefallHUDController?) -> CGImage? {
        let tmpPath = "/tmp/freefall_cap_fallback.png"
        hud?.setCaptureHidden(true)
        Thread.sleep(forTimeInterval: 0.04)
        defer { hud?.setCaptureHidden(false) }

        let proc = Process()
        proc.executableURL = URL(fileURLWithPath: "/Applications/oh-snap.app/Contents/MacOS/oh-snap")
        proc.arguments = ["capture", "screen", "--screen", "0", "--out", tmpPath, "--no-clipboard", "--json"]
        proc.standardOutput = Pipe()
        proc.standardError = Pipe()
        guard (try? proc.run()) != nil else { return nil }
        proc.waitUntilExit()
        guard proc.terminationStatus == 0,
              let src = CGImageSourceCreateWithURL(URL(fileURLWithPath: tmpPath) as CFURL, nil),
              let fullDisplay = CGImageSourceCreateImageAtIndex(src, 0, nil) else {
            return nil
        }
        let mainBounds = CGDisplayBounds(CGMainDisplayID())
        let dispW = max(1.0, mainBounds.width)
        let dispH = max(1.0, mainBounds.height)
        let scaleX = Double(fullDisplay.width) / dispW
        let scaleY = Double(fullDisplay.height) / dispH
        let clampedFrame = CGRect(
            x: max(0.0, winFrame.minX - mainBounds.minX),
            y: max(0.0, winFrame.minY - mainBounds.minY),
            width: min(dispW - max(0.0, winFrame.minX - mainBounds.minX), winFrame.width),
            height: min(dispH - max(0.0, winFrame.minY - mainBounds.minY), winFrame.height)
        )
        let cropRect = CGRect(
            x: clampedFrame.minX * scaleX,
            y: clampedFrame.minY * scaleY,
            width: max(64.0, clampedFrame.width * scaleX),
            height: max(64.0, clampedFrame.height * scaleY)
        ).integral
        let cropped = fullDisplay.cropping(to: cropRect) ?? fullDisplay
        let longEdge = Double(max(cropped.width, cropped.height))
        if longEdge <= maxLongEdge { return cropped }
        let ratio = maxLongEdge / longEdge
        let outW = max(64, Int((Double(cropped.width) * ratio).rounded()))
        let outH = max(64, Int((Double(cropped.height) * ratio).rounded()))
        if let ctx = CGContext(
            data: nil, width: outW, height: outH, bitsPerComponent: 8, bytesPerRow: outW * 4,
            space: CGColorSpaceCreateDeviceRGB(), bitmapInfo: CGImageAlphaInfo.premultipliedLast.rawValue
        ) {
            ctx.interpolationQuality = .high
            ctx.draw(cropped, in: CGRect(x: 0, y: 0, width: outW, height: outH))
            if let scaled = ctx.makeImage() { return scaled }
        }
        return cropped
    }

    private func captureCleanActiveWindow(maxLongEdge: Double = 1360.0, hud: FreefallHUDController? = nil) async -> (image: CGImage?, winFrame: CGRect, appName: String, windowTitle: String, pid: pid_t) {
        let appInfo = activeAppInfo()
        let content: SCShareableContent
        do {
            content = try await SCShareableContent.excludingDesktopWindows(false, onScreenWindowsOnly: true)
        } catch {
            let axInfo = axWindowInfo(pid: appInfo.pid)
            let mainBounds = CGDisplayBounds(CGMainDisplayID())
            let fallbackFrame = axInfo.frame ?? mainBounds
            let img = captureViaOhSnap(winFrame: fallbackFrame, maxLongEdge: maxLongEdge, hud: hud)
            return (img, fallbackFrame, appInfo.name, axInfo.title.isEmpty ? "SCERR_FALLBACK" : axInfo.title, appInfo.pid)
        }
        let ownApps = content.applications.filter { $0.processID == getpid() }
        let candidates = content.windows.filter { win in
            win.owningApplication?.processID == appInfo.pid
                && win.windowLayer == 0
                && win.isOnScreen
                && win.frame.width >= 120
                && win.frame.height >= 120
        }.sorted { ($0.frame.width * $0.frame.height) > ($1.frame.width * $1.frame.height) }

        let targetWindow = candidates.first
        let fallbackDisplay = content.displays.first
        let winFrame = targetWindow?.frame ?? fallbackDisplay?.frame ?? CGRect(x: 0, y: 0, width: 1470, height: 956)
        let center = CGPoint(x: winFrame.midX, y: winFrame.midY)
        let display = content.displays.first { $0.frame.contains(center) } ?? fallbackDisplay
        guard let display else {
            return (nil, winFrame, appInfo.name, targetWindow?.title ?? "", appInfo.pid)
        }

        let filter = SCContentFilter(display: display, excludingApplications: ownApps, exceptingWindows: [])
        let config = SCStreamConfiguration()
        let localSource = CGRect(
            x: max(0, winFrame.minX - display.frame.minX),
            y: max(0, winFrame.minY - display.frame.minY),
            width: min(winFrame.width, display.frame.width),
            height: min(winFrame.height, display.frame.height)
        )
        config.sourceRect = localSource
        let scaleFactor = min(Double(filter.pointPixelScale), maxLongEdge / max(1.0, max(localSource.width, localSource.height)))
        config.width = max(64, Int((localSource.width * scaleFactor).rounded()))
        config.height = max(64, Int((localSource.height * scaleFactor).rounded()))
        config.showsCursor = false

        do {
            let captured = try await SCScreenshotManager.captureImage(contentFilter: filter, configuration: config)
            return (captured, winFrame, appInfo.name, targetWindow?.title ?? "", appInfo.pid)
        } catch {
            NSLog("FreefallVision captureImage error: \(error)")
            // Fallback: capture via oh-snap CLI if ScreenCaptureKit refuses TCC over SSH
            let tmpPath = "/tmp/freefall_cap_fallback.png"
            let proc = Process()
            proc.executableURL = URL(fileURLWithPath: "/Applications/oh-snap.app/Contents/MacOS/oh-snap")
            proc.arguments = ["capture", "screen", "--screen", "0", "--out", tmpPath, "--no-clipboard", "--json"]
            proc.standardOutput = Pipe()
            proc.standardError = Pipe()
            if (try? proc.run()) != nil {
                proc.waitUntilExit()
                if let src = CGImageSourceCreateWithURL(URL(fileURLWithPath: tmpPath) as CFURL, nil),
                   let fullDisplay = CGImageSourceCreateImageAtIndex(src, 0, nil) {
                    let scaleX = Double(fullDisplay.width) / max(1.0, display.frame.width)
                    let scaleY = Double(fullDisplay.height) / max(1.0, display.frame.height)
                    let cropRect = CGRect(
                        x: localSource.minX * scaleX,
                        y: localSource.minY * scaleY,
                        width: localSource.width * scaleX,
                        height: localSource.height * scaleY
                    ).integral
                    let cropped = fullDisplay.cropping(to: cropRect) ?? fullDisplay
                    return (cropped, winFrame, appInfo.name, targetWindow?.title ?? "", appInfo.pid)
                }
            }
            return (nil, winFrame, appInfo.name, "CAPERR:\(error.localizedDescription)", appInfo.pid)
        }
    }

    private func cropRegionFocus(fullImage: CGImage, winFrame: CGRect, zoomX: Double, zoomY: Double) -> (CGImage, [Double]) {
        let clampedX = max(0.0, min(1.0, zoomX))
        let clampedY = max(0.0, min(1.0, zoomY))
        let halfW = min(0.5, 200.0 / max(1.0, winFrame.width))
        let halfH = min(0.5, 200.0 / max(1.0, winFrame.height))
        let minX = max(0.0, min(1.0 - halfW * 2.0, clampedX - halfW))
        let minY = max(0.0, min(1.0 - halfH * 2.0, clampedY - halfH))
        let normW = min(1.0 - minX, halfW * 2.0)
        let normH = min(1.0 - minY, halfH * 2.0)
        let pixelRect = CGRect(
            x: minX * Double(fullImage.width),
            y: minY * Double(fullImage.height),
            width: max(32.0, normW * Double(fullImage.width)),
            height: max(32.0, normH * Double(fullImage.height))
        ).integral
        let cropped = fullImage.cropping(to: pixelRect) ?? fullImage
        let outSize = 800
        if let ctx = CGContext(
            data: nil, width: outSize, height: outSize, bitsPerComponent: 8, bytesPerRow: outSize * 4,
            space: CGColorSpaceCreateDeviceRGB(), bitmapInfo: CGImageAlphaInfo.premultipliedLast.rawValue
        ) {
            ctx.interpolationQuality = .high
            ctx.draw(cropped, in: CGRect(x: 0, y: 0, width: outSize, height: outSize))
            if let scaled = ctx.makeImage() {
                return (scaled, [minX, minY, normW, normH])
            }
        }
        return (cropped, [minX, minY, normW, normH])
    }

    private func parseCDPBoxes(from rawJSON: String?) -> [VisionBox] {
        guard let rawJSON, !rawJSON.isEmpty, let data = rawJSON.data(using: .utf8),
              let array = try? JSONSerialization.jsonObject(with: data) as? [[String: Any]] else {
            return []
        }
        var results: [VisionBox] = []
        for entry in array {
            guard let x = entry["x"] as? Double, let y = entry["y"] as? Double,
                  let w = entry["w"] as? Double, let h = entry["h"] as? Double,
                  w >= 0.008, h >= 0.008 else { continue }
            let label = String((entry["label"] as? String) ?? "el").prefix(48)
            results.append(makeBox(source: "cdp", label: String(label), x: x, y: y, w: w, h: h))
        }
        return results
    }

    private func stringAttr(_ element: AXUIElement, _ attr: CFString) -> String {
        var valueRef: CFTypeRef?
        guard AXUIElementCopyAttributeValue(element, attr, &valueRef) == .success,
              let text = valueRef as? String else { return "" }
        return text.trimmingCharacters(in: .whitespacesAndNewlines)
    }

    private func rectAttr(_ element: AXUIElement) -> CGRect? {
        var posRef: CFTypeRef?
        var sizeRef: CFTypeRef?
        guard AXUIElementCopyAttributeValue(element, kAXPositionAttribute as CFString, &posRef) == .success,
              AXUIElementCopyAttributeValue(element, kAXSizeAttribute as CFString, &sizeRef) == .success,
              let posRef, let sizeRef else { return nil }
        var point = CGPoint.zero
        var size = CGSize.zero
        guard AXValueGetValue(posRef as! AXValue, .cgPoint, &point),
              AXValueGetValue(sizeRef as! AXValue, .cgSize, &size),
              size.width >= 10, size.height >= 10 else { return nil }
        return CGRect(origin: point, size: size)
    }

    private func collectAXBoxes(pid: pid_t, appName: String, winFrame: CGRect) -> [VisionBox] {
        guard pid > 0, winFrame.width > 10, winFrame.height > 10 else { return [] }
        let appElem = AXUIElementCreateApplication(pid)
        var winRef: CFTypeRef?
        if AXUIElementCopyAttributeValue(appElem, kAXFocusedWindowAttribute as CFString, &winRef) != .success {
            _ = AXUIElementCopyAttributeValue(appElem, kAXMainWindowAttribute as CFString, &winRef)
        }
        guard let rootWin = winRef else { return [] }
        let inBrowser = appName.lowercased().contains("chrome") || appName.lowercased().contains("safari")
        let interestingRoles: Set<String> = [
            kAXButtonRole as String, "AXLink", kAXTextFieldRole as String,
            kAXTextAreaRole as String, kAXCheckBoxRole as String, kAXRadioButtonRole as String,
            kAXPopUpButtonRole as String, kAXMenuButtonRole as String, "AXTab"
        ]
        var out: [VisionBox] = []
        var visited = 0

        func walk(_ element: AXUIElement, depth: Int) {
            if depth > 10 || visited >= 180 || out.count >= 60 { return }
            visited += 1
            let role = stringAttr(element, kAXRoleAttribute as CFString)
            if interestingRoles.contains(role), let frame = rectAttr(element) {
                let rawTitle = stringAttr(element, kAXTitleAttribute as CFString)
                let rawDesc = stringAttr(element, kAXDescriptionAttribute as CFString)
                let rawVal = stringAttr(element, kAXValueAttribute as CFString)
                let label = [rawTitle, rawDesc, rawVal].first { !$0.isEmpty } ?? role.replacingOccurrences(of: "AX", with: "")
                let lower = label.lowercased().trimmingCharacters(in: .whitespacesAndNewlines)
                let exactBrowserNoise: Set<String> = ["back", "forward", "reload", "extensions", "chrome", "new tab", "home", "close", "button"]
                let isTrafficLight = (frame.minY - winFrame.minY) / winFrame.height < 0.05 && (frame.minX - winFrame.minX) / winFrame.width < 0.08 && lower == "button"
                let isNoise = isTrafficLight || (inBrowser && (exactBrowserNoise.contains(lower) || browserNoiseTokens.contains { lower.contains($0) }))
                if !isNoise {
                    let nx = (frame.minX - winFrame.minX) / winFrame.width
                    let ny = (frame.minY - winFrame.minY) / winFrame.height
                    let nw = frame.width / winFrame.width
                    let nh = frame.height / winFrame.height
                    if nx >= -0.02, ny >= -0.02, nx < 0.99, ny < 0.99, nw >= 0.008, nh >= 0.008 {
                        out.append(makeBox(source: "ax", label: String(label.prefix(44)), x: nx, y: ny, w: nw, h: nh))
                    }
                }
            }
            var kidsRef: CFTypeRef?
            if AXUIElementCopyAttributeValue(element, kAXChildrenAttribute as CFString, &kidsRef) == .success,
               let kids = kidsRef as? [AXUIElement] {
                for kid in kids.prefix(24) {
                    walk(kid, depth: depth + 1)
                }
            }
        }
        walk(rootWin as! AXUIElement, depth: 0)
        return out
    }

    private func collectVisionOCRBoxes(image: CGImage) -> [VisionBox] {
        var out: [VisionBox] = []
        let request = VNRecognizeTextRequest()
        request.recognitionLevel = .accurate
        request.usesLanguageCorrection = true
        request.recognitionLanguages = ["en-US"]
        let handler = VNImageRequestHandler(cgImage: image, options: [:])
        guard (try? handler.perform([request])) != nil, let observations = request.results else {
            return []
        }
        for obs in observations.prefix(60) {
            guard let top = obs.topCandidates(1).first else { continue }
            let text = top.string.trimmingCharacters(in: .whitespacesAndNewlines)
            guard text.count >= 2, top.confidence >= 0.45 else { continue }
            let bb = obs.boundingBox
            // Apple Vision origin is bottom-left -> flip Y to top-left normalized [0,1].
            let yTop = 1.0 - (bb.origin.y + bb.size.height)
            guard bb.size.width >= 0.01, bb.size.height >= 0.01 else { continue }
            out.append(makeBox(source: "ocr", label: String(text.prefix(40)), x: bb.origin.x, y: yTop, w: bb.size.width, h: bb.size.height))
        }
        return out
    }

    private func collectYoloIconBoxes(image: CGImage) -> [VisionBox] {
        guard let vnModel = visionModel else { return [] }
        var out: [VisionBox] = []
        let request = VNCoreMLRequest(model: vnModel)
        request.imageCropAndScaleOption = .scaleFill
        let handler = VNImageRequestHandler(cgImage: image, options: [:])
        guard (try? handler.perform([request])) != nil, let results = request.results else {
            return []
        }
        if let objects = results as? [VNRecognizedObjectObservation] {
            for obj in objects.prefix(40) where obj.confidence >= 0.25 {
                let bb = obj.boundingBox
                let yTop = 1.0 - (bb.origin.y + bb.size.height)
                if bb.size.width >= 0.012, bb.size.height >= 0.012 {
                    out.append(makeBox(source: "yolo", label: "icon", x: bb.origin.x, y: yTop, w: bb.size.width, h: bb.size.height))
                }
            }
            return out
        }
        if let features = results as? [VNCoreMLFeatureValueObservation],
           let multiArray = features.first?.featureValue.multiArrayValue {
            let shape = multiArray.shape.map { $0.intValue }
            // YOLOv8/v11 raw output: [1, 5, 8400] or [1, 8400, 5] -> (cx, cy, w, h, conf)
            if shape.count == 3 && (shape[1] == 5 || shape[2] == 5) {
                let channelsFirst = shape[1] == 5
                let numBoxes = channelsFirst ? shape[2] : shape[1]
                let ptr = multiArray.dataPointer.bindMemory(to: Float.self, capacity: multiArray.count)
                var rawCandidates: [(Double, Double, Double, Double, Float)] = []
                for idx in 0..<numBoxes {
                    let conf: Float
                    let cxPx: Float
                    let cyPx: Float
                    let wPx: Float
                    let hPx: Float
                    if channelsFirst {
                        cxPx = ptr[0 * numBoxes + idx]
                        cyPx = ptr[1 * numBoxes + idx]
                        wPx = ptr[2 * numBoxes + idx]
                        hPx = ptr[3 * numBoxes + idx]
                        conf = ptr[4 * numBoxes + idx]
                    } else {
                        let base = idx * 5
                        cxPx = ptr[base]
                        cyPx = ptr[base + 1]
                        wPx = ptr[base + 2]
                        hPx = ptr[base + 3]
                        conf = ptr[base + 4]
                    }
                    guard conf >= 0.30 else { continue }
                    let scale = max(cxPx, cyPx, wPx, hPx) > 2.0 ? 640.0 : 1.0
                    let nw = Double(wPx) / scale
                    let nh = Double(hPx) / scale
                    let nx = Double(cxPx) / scale - nw * 0.5
                    let ny = Double(cyPx) / scale - nh * 0.5
                    if nw >= 0.012, nh >= 0.012, nx >= -0.02, ny >= -0.02, nx + nw <= 1.02, ny + nh <= 1.02 {
                        rawCandidates.append((nx, ny, nw, nh, conf))
                    }
                }
                rawCandidates.sort { $0.4 > $1.4 }
                for cand in rawCandidates.prefix(40) {
                    out.append(makeBox(source: "yolo", label: "icon", x: cand.0, y: cand.1, w: cand.2, h: cand.3))
                }
            }
        }
        return out
    }

    private func makeBox(source: String, label: String, x: Double, y: Double, w: Double, h: Double) -> VisionBox {
        let cx = max(0.0, min(1.0, x))
        let cy = max(0.0, min(1.0, y))
        let cw = max(0.0, min(1.0 - cx, w))
        let ch = max(0.0, min(1.0 - cy, h))
        let midX = cx + cw * 0.5
        let midY = cy + ch * 0.5
        let zone: String
        if midY < 0.14 {
            zone = "TOP/NAV"
        } else if midX < 0.18 || midX > 0.82 {
            zone = "SIDEBAR"
        } else {
            zone = "FEED/MAIN"
        }
        return VisionBox(mark: 0, source: source, label: label, zone: zone, x: cx, y: cy, w: cw, h: ch, cx: midX, cy: midY)
    }

    private func iou(_ a: VisionBox, _ b: VisionBox) -> Double {
        let ix1 = max(a.x, b.x)
        let iy1 = max(a.y, b.y)
        let ix2 = min(a.x + a.w, b.x + b.w)
        let iy2 = min(a.y + a.h, b.y + b.h)
        let iw = max(0.0, ix2 - ix1)
        let ih = max(0.0, iy2 - iy1)
        let inter = iw * ih
        if inter <= 0 { return 0.0 }
        let union = a.w * a.h + b.w * b.h - inter
        return union > 0 ? inter / union : 0.0
    }

    private func mergeAndDedupe(all: [VisionBox], maxCount: Int = 30) -> [VisionBox] {
        let priority: [String: Int] = ["cdp": 4, "ax": 3, "ocr": 2, "yolo": 1]
        let yoloPool = all.filter { $0.source == "yolo" }
        let reserveYolo = min(8, yoloPool.count)
        let nonYoloCap = maxCount - reserveYolo
        let nonYolo = all.filter { $0.source != "yolo" }.sorted {
            let pa = priority[$0.source] ?? 0
            let pb = priority[$1.source] ?? 0
            if pa != pb { return pa > pb }
            return ($0.w * $0.h) < ($1.w * $1.h)
        }
        var kept: [VisionBox] = []
        for candidate in nonYolo {
            if kept.contains(where: { iou($0, candidate) > 0.6 }) { continue }
            var assigned = candidate
            assigned.mark = kept.count + 1
            kept.append(assigned)
            if kept.count >= nonYoloCap { break }
        }
        for candidate in yoloPool.sorted(by: { ($0.w * $0.h) < ($1.w * $1.h) }) {
            if kept.contains(where: { iou($0, candidate) > 0.6 }) { continue }
            var assigned = candidate
            assigned.mark = kept.count + 1
            kept.append(assigned)
            if kept.count >= maxCount { break }
        }
        return kept
    }

    private func grayscale32(from image: CGImage) -> [UInt8] {
        let side = 32
        var pixels = [UInt8](repeating: 0, count: side * side)
        guard let ctx = CGContext(
            data: &pixels, width: side, height: side, bitsPerComponent: 8, bytesPerRow: side,
            space: CGColorSpaceCreateDeviceGray(), bitmapInfo: CGImageAlphaInfo.none.rawValue
        ) else { return pixels }
        ctx.interpolationQuality = .low
        ctx.draw(image, in: CGRect(x: 0, y: 0, width: side, height: side))
        return pixels
    }

    private func computeDhash(_ gray32: [UInt8]) -> UInt64 {
        guard gray32.count == 1024 else { return 0 }
        var hash: UInt64 = 0
        var bit = 0
        for row in 0..<8 {
            let ry = row * 4 + 2
            for col in 0..<8 {
                let left = gray32[ry * 32 + col * 3 + 2]
                let right = gray32[ry * 32 + (col + 1) * 3 + 2]
                if left > right { hash |= (UInt64(1) << UInt64(bit)) }
                bit += 1
            }
        }
        return hash
    }

    private func computeVisualDiff(cleanImage: CGImage, appKey: String) -> (changed: Bool, diffPct: Double, zone: [Double], dhashHex: String) {
        let gray = grayscale32(from: cleanImage)
        let dhash = computeDhash(gray)
        let dhashHex = String(format: "%016llx", dhash)
        defer {
            lastAppKey = appKey
            lastGray32 = gray
            lastDhash = dhash
        }
        guard appKey == lastAppKey, lastGray32.count == 1024 else {
            return (true, 100.0, [0.5, 0.5], dhashHex)
        }
        var changedCount = 0
        var bestTileEnergy = 0.0
        var bestTile = [0.5, 0.5]
        for tileY in 0..<8 {
            for tileX in 0..<8 {
                var tileSum = 0.0
                for dy in 0..<4 {
                    for dx in 0..<4 {
                        let idx = (tileY * 4 + dy) * 32 + (tileX * 4 + dx)
                        let diff = abs(Double(gray[idx]) - Double(lastGray32[idx]))
                        if diff >= 12.0 { changedCount += 1 }
                        tileSum += diff * diff
                    }
                }
                let mse = tileSum / 16.0
                if mse > bestTileEnergy {
                    bestTileEnergy = mse
                    bestTile = [(Double(tileX) + 0.5) / 8.0, (Double(tileY) + 0.5) / 8.0]
                }
            }
        }
        let diffPct = (Double(changedCount) / 1024.0) * 100.0
        let hamming = (dhash ^ lastDhash).nonzeroBitCount
        let changed = diffPct >= 0.35 || hamming >= 4
        return (changed, (diffPct * 100.0).rounded() / 100.0, bestTile, dhashHex)
    }

    private func renderSoMJPEG(baseImage: CGImage, boxes: [VisionBox], prevClickX: Double?, prevClickY: Double?) -> Data? {
        let width = baseImage.width
        let height = baseImage.height
        guard let ctx = CGContext(
            data: nil, width: width, height: height, bitsPerComponent: 8, bytesPerRow: width * 4,
            space: CGColorSpaceCreateDeviceRGB(), bitmapInfo: CGImageAlphaInfo.premultipliedLast.rawValue
        ) else { return nil }
        ctx.draw(baseImage, in: CGRect(x: 0, y: 0, width: width, height: height))

        let nsCtx = NSGraphicsContext(cgContext: ctx, flipped: false)
        NSGraphicsContext.saveGraphicsState()
        NSGraphicsContext.current = nsCtx
        let labelFont = NSFont.boldSystemFont(ofSize: max(11.0, CGFloat(height) * 0.014))

        for box in boxes {
            // CoreGraphics uses bottom-left origin; flip our top-left normalized box.
            let rx = CGFloat(box.x) * CGFloat(width)
            let rw = CGFloat(box.w) * CGFloat(width)
            let rh = CGFloat(box.h) * CGFloat(height)
            let ry = CGFloat(1.0 - (box.y + box.h)) * CGFloat(height)
            let strokeColor: NSColor
            switch box.source {
            case "cdp": strokeColor = NSColor(calibratedRed: 0.15, green: 0.85, blue: 1.0, alpha: 0.9)
            case "ax": strokeColor = NSColor(calibratedRed: 1.0, green: 0.55, blue: 0.10, alpha: 0.9)
            case "ocr": strokeColor = NSColor(calibratedRed: 1.0, green: 0.85, blue: 0.20, alpha: 0.85)
            default: strokeColor = NSColor(calibratedRed: 0.95, green: 0.35, blue: 0.85, alpha: 0.9)
            }
            ctx.setStrokeColor(strokeColor.cgColor)
            ctx.setLineWidth(1.8)
            ctx.stroke(CGRect(x: rx, y: ry, width: rw, height: rh))

            let tag = "#\(box.mark)"
            let attrs: [NSAttributedString.Key: Any] = [
                .font: labelFont,
                .foregroundColor: NSColor.black
            ]
            let tagSize = (tag as NSString).size(withAttributes: attrs)
            let pillW = tagSize.width + 6
            let pillH = tagSize.height + 2
            let pillX = max(2, min(CGFloat(width) - pillW - 2, rx - 2))
            let pillY = max(2, min(CGFloat(height) - pillH - 2, ry + rh - 2))
            ctx.setFillColor(strokeColor.cgColor)
            ctx.fill(CGRect(x: pillX, y: pillY, width: pillW, height: pillH))
            (tag as NSString).draw(at: CGPoint(x: pillX + 3, y: pillY + 1), withAttributes: attrs)
        }

        // GUI-Cursor red dot at previous click location.
        if let px = prevClickX, let py = prevClickY, px >= 0.0, px <= 1.0, py >= 0.0, py <= 1.0 {
            let dotX = CGFloat(px) * CGFloat(width)
            let dotY = CGFloat(1.0 - py) * CGFloat(height)
            ctx.setStrokeColor(NSColor.red.cgColor)
            ctx.setLineWidth(3.0)
            ctx.strokeEllipse(in: CGRect(x: dotX - 11, y: dotY - 11, width: 22, height: 22))
            ctx.setFillColor(NSColor(calibratedRed: 1.0, green: 0.1, blue: 0.1, alpha: 0.85).cgColor)
            ctx.fillEllipse(in: CGRect(x: dotX - 4, y: dotY - 4, width: 8, height: 8))
        }
        NSGraphicsContext.restoreGraphicsState()

        guard let outImage = ctx.makeImage() else { return nil }
        let outData = NSMutableData()
        guard let dest = CGImageDestinationCreateWithData(outData, UTType.jpeg.identifier as CFString, 1, nil) else {
            return nil
        }
        CGImageDestinationAddImage(dest, outImage, [kCGImageDestinationLossyCompressionQuality: 0.82] as CFDictionary)
        guard CGImageDestinationFinalize(dest) else { return nil }
        return outData as Data
    }

    func visionLook(call: AgentCall, hud: FreefallHUDController? = nil) async -> AgentReply {
        let totalStart = Date()
        let capStart = Date()
        let captured = await captureCleanActiveWindow(hud: hud)
        let captureMs = Int(Date().timeIntervalSince(capStart) * 1000.0)
        guard let fullImage = captured.image else {
            return AgentReply("ScreenCaptureKit failed (\(captured.windowTitle))", isError: true)
        }
        self.lastWinFrame = captured.winFrame

        let diff = computeVisualDiff(cleanImage: fullImage, appKey: "\(captured.appName)|\(captured.windowTitle)")
        var targetImage = fullImage
        var zoomActive = false
        var zoomRect: [Double] = [0.0, 0.0, 1.0, 1.0]
        if let zx = call.zoomX, let zy = call.zoomY {
            let zoomed = cropRegionFocus(fullImage: fullImage, winFrame: captured.winFrame, zoomX: zx, zoomY: zy)
            targetImage = zoomed.0
            zoomRect = zoomed.1
            zoomActive = true
        }

        let axStart = Date()
        let cdpBoxes = zoomActive ? [] : parseCDPBoxes(from: call.text)
        let axBoxes = zoomActive ? [] : collectAXBoxes(pid: captured.pid, appName: captured.appName, winFrame: captured.winFrame)
        let axMs = Int(Date().timeIntervalSince(axStart) * 1000.0)

        let ocrStart = Date()
        let ocrBoxes = collectVisionOCRBoxes(image: targetImage)
        let ocrMs = Int(Date().timeIntervalSince(ocrStart) * 1000.0)

        let yoloStart = Date()
        let yoloBoxes = collectYoloIconBoxes(image: targetImage)
        let yoloMs = Int(Date().timeIntervalSince(yoloStart) * 1000.0)

        let appLow = captured.appName.trimmingCharacters(in: .whitespacesAndNewlines).lowercased()
        let winLow = captured.windowTitle.trimmingCharacters(in: .whitespacesAndNewlines).lowercased()
        let hideChromeTopToolbar = !zoomActive
            && appLow.contains("chrome")
            && !winLow.isEmpty
            && !winLow.hasPrefix("new tab")
            && winLow != "google chrome"
            && winLow != "untitled"
            && winLow != "untitled - google chrome"
            && !winLow.contains("about:blank")
        let rawCandidates = cdpBoxes + axBoxes + ocrBoxes + yoloBoxes
        let filteredCandidates = hideChromeTopToolbar
            ? rawCandidates.filter { $0.source == "cdp" || $0.cy >= 0.068 }
            : rawCandidates
        let merged = mergeAndDedupe(all: filteredCandidates.isEmpty ? rawCandidates : filteredCandidates, maxCount: 30)
        let jpeg = renderSoMJPEG(baseImage: targetImage, boxes: merged, prevClickX: call.x, prevClickY: call.y)
        let totalMs = Int(Date().timeIntervalSince(totalStart) * 1000.0)

        let meta = VisionResultMeta(
            app: captured.appName,
            windowTitle: captured.windowTitle,
            winX: captured.winFrame.minX,
            winY: captured.winFrame.minY,
            winW: captured.winFrame.width,
            winH: captured.winFrame.height,
            imgW: targetImage.width,
            imgH: targetImage.height,
            boxes: merged,
            visualChanged: diff.changed,
            visualDiffPct: diff.diffPct,
            visualDiffZone: diff.zone,
            dhash: diff.dhashHex,
            zoomActive: zoomActive,
            zoomRect: zoomRect,
            captureMs: captureMs,
            axMs: axMs,
            ocrMs: ocrMs,
            yoloMs: yoloMs,
            totalMs: totalMs,
            yoloLoaded: yoloLoaded
        )
        let encoder = JSONEncoder()
        let jsonString = (try? encoder.encode(meta)).flatMap { String(data: $0, encoding: .utf8) } ?? "{}"
        var reply = AgentReply(jsonString, isError: false)
        reply.picture = jpeg
        return reply
    }

    func logicalPoint(normX: Double, normY: Double) -> CGPoint {
        let clampedX = max(0.005, min(0.995, normX))
        let clampedY = max(0.005, min(0.995, normY))
        let rawX = lastWinFrame.minX + clampedX * lastWinFrame.width
        let rawY = lastWinFrame.minY + clampedY * lastWinFrame.height
        let display = CGDisplayBounds(CGMainDisplayID())
        let safeX = max(display.minX + 4.0, min(display.maxX - 4.0, rawX))
        let safeY = max(display.minY + 4.0, min(display.maxY - 4.0, rawY))
        return CGPoint(x: safeX, y: safeY)
    }

    private func glideCursor(to point: CGPoint, hud: FreefallHUDController) async {
        let start = hud.state.lastGlobalCursorPoint ?? CGEvent(source: nil)?.location ?? point
        let dist = hypot(point.x - start.x, point.y - start.y)
        if dist > 6 {
            let steps = max(10, min(16, Int(dist / 38.0)))
            for step in 1...steps {
                let progress = CGFloat(step) / CGFloat(steps)
                let eased = progress * progress * (3.0 - 2.0 * progress)
                let pos = CGPoint(x: start.x + (point.x - start.x) * eased, y: start.y + (point.y - start.y) * eased)
                let move = CGEvent(mouseEventSource: syntheticSource, mouseType: .mouseMoved, mouseCursorPosition: pos, mouseButton: .left)
                move?.flags = []
                tagSynthetic(move)
                move?.post(tap: .cghidEventTap)
                hud.updateAICursor(globalTopLeftPoint: pos, animated: false)
                if step < steps {
                    try? await Task.sleep(for: .milliseconds(12))
                }
            }
        }
        hud.updateAICursor(globalTopLeftPoint: point, animated: false)
    }

    func performMouseAction(call: AgentCall, hud: FreefallHUDController, onClick: ((CGPoint) -> Void)? = nil) async -> AgentReply {
        guard let nx = call.x, let ny = call.y else {
            return AgentReply("Missing normalized x/y coordinates.", isError: true)
        }
        let target = logicalPoint(normX: nx, normY: ny)
        await glideCursor(to: target, hud: hud)

        switch call.tool {
        case .hover_xy:
            return AgentReply("Hovered at logical (\(Int(target.x)), \(Int(target.y)))")
        case .click_xy:
            hud.pulseClick()
            onClick?(target)
            postButton(at: target, button: .left, clickCount: 1)
            return AgentReply("Clicked at logical (\(Int(target.x)), \(Int(target.y)))")
        case .double_click_xy:
            hud.pulseClick()
            onClick?(target)
            postButton(at: target, button: .left, clickCount: 2)
            return AgentReply("Double-clicked at logical (\(Int(target.x)), \(Int(target.y)))")
        case .right_click_xy:
            hud.pulseClick()
            onClick?(target)
            postButton(at: target, button: .right, clickCount: 1)
            return AgentReply("Right-clicked at logical (\(Int(target.x)), \(Int(target.y)))")
        case .drag_xy:
            guard let nx2 = call.x2, let ny2 = call.y2 else {
                return AgentReply("Missing x2/y2 for drag_xy.", isError: true)
            }
            let endPt = logicalPoint(normX: nx2, normY: ny2)
            let isTextSelect = (call.text?.trimmingCharacters(in: .whitespacesAndNewlines).lowercased() == "select")
            let dragMode: FreefallCursorMode = isTextSelect ? .type : .drag
            hud.updateAICursor(globalTopLeftPoint: target, animated: true, mode: dragMode)
            if isTextSelect {
                try? await Task.sleep(for: .milliseconds(90))
            } else {
                hud.setCursorMode(dragMode)
            }
            let down = CGEvent(mouseEventSource: syntheticSource, mouseType: .leftMouseDown, mouseCursorPosition: target, mouseButton: .left)
            down?.flags = []
            tagSynthetic(down)
            down?.post(tap: .cghidEventTap)
            try? await Task.sleep(for: .milliseconds(40))
            let steps = 18
            for step in 1...steps {
                let progress = CGFloat(step) / CGFloat(steps)
                let pos = CGPoint(x: target.x + (endPt.x - target.x) * progress, y: target.y + (endPt.y - target.y) * progress)
                let drag = CGEvent(mouseEventSource: syntheticSource, mouseType: .leftMouseDragged, mouseCursorPosition: pos, mouseButton: .left)
                drag?.flags = []
                tagSynthetic(drag)
                drag?.post(tap: .cghidEventTap)
                hud.updateAICursor(globalTopLeftPoint: pos, animated: false, mode: dragMode)
                try? await Task.sleep(for: .milliseconds(16))
            }
            let up = CGEvent(mouseEventSource: syntheticSource, mouseType: .leftMouseUp, mouseCursorPosition: endPt, mouseButton: .left)
            up?.flags = []
            tagSynthetic(up)
            up?.post(tap: .cghidEventTap)
            hud.setCursorMode(.pointer)
            if isTextSelect {
                try? await Task.sleep(for: .milliseconds(60))
                if let selected = Self.focusedSelectedText(maxChars: 200), !selected.isEmpty {
                    let singleLine = selected.replacingOccurrences(of: "\n", with: " ")
                    return AgentReply("Selected text (\(singleLine.count) chars): \"\(singleLine)\"")
                }
                return AgentReply("Dragged select (\(Int(target.x)), \(Int(target.y))) -> (\(Int(endPt.x)), \(Int(endPt.y)))")
            }
            return AgentReply("Dragged (\(Int(target.x)), \(Int(target.y))) -> (\(Int(endPt.x)), \(Int(endPt.y)))")
        default:
            return AgentReply("Unsupported mouse tool.", isError: true)
        }
    }

    private func postButton(at point: CGPoint, button: CGMouseButton, clickCount: Int) {
        let downType: CGEventType = button == .right ? .rightMouseDown : .leftMouseDown
        let upType: CGEventType = button == .right ? .rightMouseUp : .leftMouseUp
        for index in 1...max(1, clickCount) {
            if let down = CGEvent(mouseEventSource: syntheticSource, mouseType: downType, mouseCursorPosition: point, mouseButton: button),
               let up = CGEvent(mouseEventSource: syntheticSource, mouseType: upType, mouseCursorPosition: point, mouseButton: button) {
                down.setIntegerValueField(.mouseEventClickState, value: Int64(index))
                up.setIntegerValueField(.mouseEventClickState, value: Int64(index))
                down.flags = []
                up.flags = []
                tagSynthetic(down)
                tagSynthetic(up)
                down.post(tap: .cghidEventTap)
                Thread.sleep(forTimeInterval: 0.025)
                up.post(tap: .cghidEventTap)
                if index < clickCount { Thread.sleep(forTimeInterval: 0.04) }
            }
        }
    }
}
