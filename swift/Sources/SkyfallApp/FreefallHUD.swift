import AppKit
import ApplicationServices
import CoreGraphics
import Darwin
import SwiftUI
import SkyfallSession

// ---------------------------------------------------------------------------
// FreefallHUD: Skydive-inspired top-center floating capsule and thought card
// built with true native macOS Tahoe Liquid Glass (GlassEffectContainer +
// .glassEffect(.regular)) and the custom Freefall logo.
// ---------------------------------------------------------------------------

enum FreefallCursorMode: String {
    case pointer
    case click
    case scrollUp
    case scrollDown
    case type
    case drag
}

@MainActor
final class FreefallHUDState: ObservableObject {
    @Published var stateLabel: String = "AWAKE"
    @Published var goal: String = ""
    @Published var step: Int = 0
    @Published var dayLabel: String = "DAY 0"
    @Published var crashes: Int = 0
    @Published var thought: String = ""
    @Published var thoughtVisible: Bool = false
    @Published var runStartDate: Date = FreefallHUDState.loadRunStartDate()
    @Published var cursorPoint: CGPoint? = nil
    @Published var cursorAnimated: Bool = true
    @Published var cursorMode: FreefallCursorMode = .pointer
    @Published var clickPulse: Bool = false
    var lastGlobalCursorPoint: CGPoint? = nil
    @Published var activePointerVisible: Bool = false
    @Published var humanMouseActive: Bool = false
    @Published var topBarHoverVisible: Bool = false

    let logo: NSImage? = FreefallHUDState.loadLogo()

    static func runStartEpochURL() -> URL {
        let home = FileManager.default.homeDirectoryForCurrentUser
        return home.appendingPathComponent("Library/Application Support/Freefall/run_start_epoch.txt")
    }

    static func loadRunStartDate() -> Date {
        if let rawEnv = ProcessInfo.processInfo.environment["FREEFALL_START_EPOCH"],
           let epoch = Double(rawEnv.trimmingCharacters(in: .whitespacesAndNewlines)),
           epoch > 1_600_000_000 {
            return Date(timeIntervalSince1970: epoch)
        }
        if let rawFile = try? String(contentsOf: runStartEpochURL(), encoding: .utf8),
           let epoch = Double(rawFile.trimmingCharacters(in: .whitespacesAndNewlines)),
           epoch > 1_600_000_000 {
            return Date(timeIntervalSince1970: epoch)
        }
        return Date()
    }

    func reloadRunStartDate() {
        let loaded = FreefallHUDState.loadRunStartDate()
        if abs(loaded.timeIntervalSince(runStartDate)) > 1.0 {
            runStartDate = loaded
        }
    }

    func formattedElapsed(at now: Date) -> String {
        let elapsed = max(0, Int(now.timeIntervalSince(runStartDate)))
        let hours = elapsed / 3600
        let mins = (elapsed % 3600) / 60
        let secs = elapsed % 60
        return String(format: "%02d:%02d:%02d / 72h", hours, mins, secs)
    }

    private static func loadLogo() -> NSImage? {
        var candidates: [String] = []
        if let envPath = ProcessInfo.processInfo.environment["FREEFALL_LOGO_PATH"], !envPath.isEmpty {
            candidates.append(envPath)
        }
        let home = FileManager.default.homeDirectoryForCurrentUser.path
        candidates.append("\(home)/Documents/freefall/assets/freefall_logo.png")
        for path in candidates {
            if let image = NSImage(contentsOfFile: path) {
                return image
            }
        }
        return nil
    }

    var displayState: String {
        switch stateLabel.uppercased() {
        case "THINKING": return "Working"
        case "SLEEPING": return "Sleeping"
        case "DREAMING": return "Dreaming"
        case "STUCK": return "Stuck"
        default: return "Awake"
        }
    }

    var displayDay: String {
        let trimmed = dayLabel.trimmingCharacters(in: .whitespacesAndNewlines)
        guard !trimmed.isEmpty else { return "Day 0" }
        return trimmed.prefix(1).uppercased() + trimmed.dropFirst().lowercased()
    }

    var indicatorColor: Color {
        switch stateLabel.uppercased() {
        case "SLEEPING": return Color(nsColor: .systemIndigo)
        case "DREAMING": return Color(nsColor: .systemPurple)
        case "STUCK": return Color(nsColor: .systemRed)
        case "THINKING": return Color.primary
        default: return Color.primary
        }
    }

    var isBusy: Bool {
        let upper = stateLabel.uppercased()
        return upper == "THINKING" || upper == "DREAMING"
    }
}

struct FreefallSkydivePillView: View {
    @ObservedObject var hud: FreefallHUDState

    var body: some View {
        HStack(spacing: 10) {
            if let logo = hud.logo {
                Image(nsImage: logo)
                    .resizable()
                    .interpolation(.none)
                    .aspectRatio(contentMode: .fit)
                    .frame(width: 28, height: 28)
                    .scaleEffect(hud.isBusy ? 1.05 : 1.0)
                    .animation(.easeInOut(duration: 0.45), value: hud.isBusy)
            } else {
                Image(systemName: "cursorarrow.rays")
                    .font(.system(size: 16, weight: .semibold))
                    .foregroundStyle(.primary)
            }

            HStack(spacing: 7) {
                Text(hud.displayState)
                    .font(.system(size: 14, weight: .semibold))
                    .foregroundStyle(.primary)
                    .fixedSize(horizontal: true, vertical: true)

                TimelineView(.periodic(from: .now, by: 1.0)) { context in
                    Text(hud.formattedElapsed(at: context.date))
                        .font(.system(size: 12.5, weight: .semibold))
                        .monospacedDigit()
                        .foregroundStyle(.primary)
                        .fixedSize(horizontal: true, vertical: true)
                }

                Text("\(hud.displayDay)  Step \(hud.step)")
                    .font(.system(size: 12.5, weight: .medium))
                    .monospacedDigit()
                    .foregroundStyle(.secondary)
                    .fixedSize(horizontal: true, vertical: true)

                if hud.crashes > 0 {
                    Text("\(hud.crashes)x")
                        .font(.system(size: 12, weight: .semibold))
                        .monospacedDigit()
                        .foregroundStyle(Color(nsColor: .systemRed))
                        .fixedSize(horizontal: true, vertical: true)
                }
            }

            // Skydive-style compact square-in-circle control indicator
            ZStack {
                Circle()
                    .fill(hud.indicatorColor)
                    .frame(width: 22, height: 22)
                RoundedRectangle(cornerRadius: 2, style: .continuous)
                    .fill(Color(nsColor: .windowBackgroundColor))
                    .frame(width: 7, height: 7)
            }
        }
        .lineLimit(1)
        .padding(.leading, 8)
        .padding(.trailing, 9)
        .padding(.vertical, 6)
        .frame(maxWidth: 680)
        .fixedSize(horizontal: true, vertical: true)
        .clipShape(Capsule())
        .glassEffect(.regular, in: .capsule)
    }
}

struct FreefallSubtitlePillView: View {
    @ObservedObject var hud: FreefallHUDState

    var body: some View {
        Text(hud.thought)
            .font(.system(size: 13.5, weight: .medium))
            .foregroundStyle(.white)
            .lineSpacing(1.5)
            .lineLimit(2)
            .truncationMode(.tail)
            .multilineTextAlignment(.center)
            .fixedSize(horizontal: false, vertical: true)
            .frame(maxWidth: 520)
            .padding(.horizontal, 16)
            .padding(.vertical, 8)
            .background(
                RoundedRectangle(cornerRadius: 12, style: .continuous)
                    .fill(Color(red: 17.0 / 255.0, green: 17.0 / 255.0, blue: 20.0 / 255.0).opacity(0.76))
            )
            .overlay(
                RoundedRectangle(cornerRadius: 12, style: .continuous)
                    .strokeBorder(Color.white.opacity(0.14), lineWidth: 0.5)
            )
            .shadow(color: .black.opacity(0.28), radius: 8, y: 2)
    }
}

private struct FreefallArrowShape: Shape {
    func path(in rect: CGRect) -> Path {
        var path = Path()
        path.move(to: CGPoint(x: rect.minX, y: rect.minY))
        path.addLine(to: CGPoint(x: rect.minX, y: rect.maxY * 0.88))
        path.addLine(to: CGPoint(x: rect.width * 0.30, y: rect.maxY * 0.66))
        path.addLine(to: CGPoint(x: rect.width * 0.52, y: rect.maxY))
        path.addLine(to: CGPoint(x: rect.width * 0.68, y: rect.maxY * 0.92))
        path.addLine(to: CGPoint(x: rect.width * 0.46, y: rect.maxY * 0.58))
        path.addLine(to: CGPoint(x: rect.maxX * 0.86, y: rect.maxY * 0.54))
        path.closeSubpath()
        return path
    }
}

private struct FreefallIBeamShape: Shape {
    func path(in rect: CGRect) -> Path {
        var path = Path()
        let midX = rect.midX
        let barHalf: CGFloat = rect.width * 0.44
        let stemHalf: CGFloat = max(1.3, rect.width * 0.12)
        let capH: CGFloat = max(2.2, rect.height * 0.12)
        path.move(to: CGPoint(x: midX - barHalf, y: rect.minY))
        path.addLine(to: CGPoint(x: midX + barHalf, y: rect.minY))
        path.addLine(to: CGPoint(x: midX + barHalf, y: rect.minY + capH))
        path.addLine(to: CGPoint(x: midX + stemHalf, y: rect.minY + capH))
        path.addLine(to: CGPoint(x: midX + stemHalf, y: rect.maxY - capH))
        path.addLine(to: CGPoint(x: midX + barHalf, y: rect.maxY - capH))
        path.addLine(to: CGPoint(x: midX + barHalf, y: rect.maxY))
        path.addLine(to: CGPoint(x: midX - barHalf, y: rect.maxY))
        path.addLine(to: CGPoint(x: midX - barHalf, y: rect.maxY - capH))
        path.addLine(to: CGPoint(x: midX - stemHalf, y: rect.maxY - capH))
        path.addLine(to: CGPoint(x: midX - stemHalf, y: rect.minY + capH))
        path.addLine(to: CGPoint(x: midX - barHalf, y: rect.minY + capH))
        path.closeSubpath()
        return path
    }
}

private struct FreefallScrollIndicatorView: View {
    let isUp: Bool
    let orange: Color

    var body: some View {
        VStack(spacing: 2) {
            Image(systemName: "chevron.up")
                .font(.system(size: 8.5, weight: .bold))
                .foregroundStyle(.white.opacity(isUp ? 1.0 : 0.38))
            Image(systemName: "chevron.down")
                .font(.system(size: 8.5, weight: .bold))
                .foregroundStyle(.white.opacity(isUp ? 0.38 : 1.0))
        }
        .frame(width: 22, height: 30)
        .background(
            RoundedRectangle(cornerRadius: 8, style: .continuous)
                .fill(orange)
        )
        .overlay(
            RoundedRectangle(cornerRadius: 8, style: .continuous)
                .stroke(Color.white, lineWidth: 1.2)
        )
        .shadow(color: .black.opacity(0.32), radius: 3, y: 1.5)
    }
}

struct FreefallPersistentCursorView: View {
    @ObservedObject var hud: FreefallHUDState

    private var badgeText: String {
        switch hud.cursorMode {
        case .scrollUp: return "Scroll ↑"
        case .scrollDown: return "Scroll ↓"
        case .drag: return "Drag"
        case .type: return "Typing"
        case .pointer, .click:
            switch hud.stateLabel.uppercased() {
            case "THINKING": return "Thinking"
            case "TYPING": return "Typing"
            case "SLEEPING": return "Sleeping"
            case "DREAMING": return "Dreaming"
            case "STUCK": return "Stuck"
            default: return "Freefall"
            }
        }
    }

    var body: some View {
        GeometryReader { geometry in
            let fallback = CGPoint(x: geometry.size.width * 0.62, y: geometry.size.height * 0.42)
            let target = hud.cursorPoint ?? fallback
            let orange = Color(red: 1.0, green: 0.42, blue: 0.10)
            let opacity: Double = (hud.activePointerVisible || hud.humanMouseActive) ? 0.0 : 0.96
            let badgeX = max(36, min(max(36, geometry.size.width - 44), target.x + 38))
            let badgeY = max(18, min(max(18, geometry.size.height - 18), target.y + 26))

            ZStack {
                if hud.cursorMode == .pointer || hud.cursorMode == .click {
                    Circle()
                        .stroke(orange.opacity(0.65), lineWidth: 2)
                        .frame(width: hud.clickPulse ? 26 : 8, height: hud.clickPulse ? 26 : 8)
                        .opacity(hud.clickPulse ? 0.85 : 0.0)
                        .position(x: target.x, y: target.y)
                        .animation(.easeOut(duration: 0.18), value: hud.clickPulse)
                }

                switch hud.cursorMode {
                case .pointer, .click:
                    FreefallArrowShape()
                        .fill(orange)
                        .overlay(
                            FreefallArrowShape()
                                .stroke(Color.white, lineWidth: 1.2)
                        )
                        .frame(width: 17, height: 22)
                        .scaleEffect(hud.clickPulse ? 0.86 : 1.0, anchor: .topLeading)
                        .shadow(color: .black.opacity(0.32), radius: 3, y: 1.5)
                        .position(x: target.x + 8.5, y: target.y + 11)
                        .animation(.easeOut(duration: 0.12), value: hud.clickPulse)
                case .scrollUp, .scrollDown:
                    FreefallScrollIndicatorView(isUp: hud.cursorMode == .scrollUp, orange: orange)
                        .position(x: target.x, y: target.y)
                case .type:
                    FreefallIBeamShape()
                        .fill(orange)
                        .overlay(
                            FreefallIBeamShape()
                                .stroke(Color.white, lineWidth: 1.1)
                        )
                        .frame(width: 12, height: 22)
                        .shadow(color: .black.opacity(0.30), radius: 2.5, y: 1)
                        .position(x: target.x, y: target.y)
                case .drag:
                    Image(systemName: "hand.draw.fill")
                        .font(.system(size: 18, weight: .semibold))
                        .foregroundStyle(orange)
                        .shadow(color: .white.opacity(0.95), radius: 0.8)
                        .shadow(color: .black.opacity(0.35), radius: 3, y: 1.5)
                        .position(x: target.x, y: target.y)
                }

                Text(badgeText)
                    .font(.system(size: 10, weight: .bold))
                    .foregroundStyle(.white)
                    .padding(.horizontal, 7)
                    .padding(.vertical, 2.5)
                    .background(Capsule().fill(orange))
                    .shadow(color: .black.opacity(0.26), radius: 3, y: 1)
                    .position(x: badgeX, y: badgeY)
            }
            .opacity(opacity)
            .animation(hud.cursorAnimated ? .easeOut(duration: 0.22) : nil, value: target)
            .animation(.easeInOut(duration: 0.20), value: opacity)
        }
        .allowsHitTesting(false)
    }
}

struct FreefallHUDOverlayView: View {
    @ObservedObject var hud: FreefallHUDState

    var body: some View {
        ZStack {
            FreefallPersistentCursorView(hud: hud)

            GlassEffectContainer(spacing: 12) {
                VStack(spacing: 0) {
                    FreefallSkydivePillView(hud: hud)
                        .padding(.top, 10)
                        .opacity(hud.topBarHoverVisible ? 1.0 : 0.0)
                        .offset(y: hud.topBarHoverVisible ? 0 : -44)
                        .animation(.easeOut(duration: 0.20), value: hud.topBarHoverVisible)

                    Spacer(minLength: 0)

                    if hud.thoughtVisible && !hud.thought.isEmpty {
                        FreefallSubtitlePillView(hud: hud)
                            .padding(.bottom, 54)
                            .transition(.opacity)
                    }
                }
                .padding(.horizontal, 24)
                .frame(maxWidth: .infinity, maxHeight: .infinity, alignment: .top)
            }
        }
        .background(Color.clear)
        .animation(.easeOut(duration: 0.22), value: hud.thoughtVisible)
    }
}

@MainActor
final class FreefallHUDController {
    let state = FreefallHUDState()
    private let overlayPanel: OverlayPanel
    private let overlayHost: NSHostingView<FreefallHUDOverlayView>
    private var hideThoughtTask: Task<Void, Never>?
    private var humanIdleTask: Task<Void, Never>?
    private var resetCursorModeTask: Task<Void, Never>?
    private var clickPulseTask: Task<Void, Never>?
    private var lastAIUpdateTime: TimeInterval = 0
    private var mouseMonitor: Any?
    nonisolated(unsafe) private var willTerminateObserver: NSObjectProtocol?
    private var backgroundCursorEnabled: Bool = false
    nonisolated(unsafe) private var systemCursorHidden: Bool = false

    init(allowCapture: Bool = true) {
        overlayHost = NSHostingView(rootView: FreefallHUDOverlayView(hud: state))
        overlayHost.sizingOptions = []
        overlayPanel = OverlayPanel(content: overlayHost, allowCapture: allowCapture)
        overlayPanel.ignoresMouseEvents = true
        overlayPanel.level = .screenSaver

        mouseMonitor = NSEvent.addGlobalMonitorForEvents(
            matching: [.mouseMoved, .leftMouseDown, .rightMouseDown, .scrollWheel]
        ) { [weak self] event in
            if event.cgEvent?.getIntegerValueField(.eventSourceUserData) == SKYFALL_EVENT_TAG {
                return
            }
            Task { @MainActor [weak self] in
                self?.noteHumanInput()
            }
        }
        willTerminateObserver = NotificationCenter.default.addObserver(
            forName: NSApplication.willTerminateNotification,
            object: nil,
            queue: .main
        ) { [weak self] _ in
            Task { @MainActor [weak self] in
                self?.setSystemCursorHidden(false)
            }
        }
    }

    deinit {
        if let observer = willTerminateObserver {
            NotificationCenter.default.removeObserver(observer)
        }
        if systemCursorHidden {
            CGDisplayShowCursor(CGMainDisplayID())
        }
    }

    private func enableBackgroundCursorControl() {
        guard !backgroundCursorEnabled else { return }
        backgroundCursorEnabled = true
        guard let handle = dlopen(nil, RTLD_NOW),
              let pMain = dlsym(handle, "CGSMainConnectionID"),
              let pProp = dlsym(handle, "CGSSetConnectionProperty") else { return }
        typealias MainConnFn = @convention(c) () -> Int32
        typealias SetPropFn = @convention(c) (Int32, Int32, CFString, CFTypeRef) -> Int32
        let mainConn = unsafeBitCast(pMain, to: MainConnFn.self)
        let setProp = unsafeBitCast(pProp, to: SetPropFn.self)
        let cid = mainConn()
        _ = setProp(cid, cid, "SetsCursorInBackground" as CFString, kCFBooleanTrue)
    }

    private func isSystemCursorVisible() -> Bool {
        guard let handle = dlopen(nil, RTLD_NOW),
              let pVis = dlsym(handle, "CGCursorIsVisible") else {
            return !systemCursorHidden
        }
        typealias VisFn = @convention(c) () -> Int32
        let visFn = unsafeBitCast(pVis, to: VisFn.self)
        return visFn() != 0
    }

    func setSystemCursorHidden(_ hidden: Bool) {
        if hidden {
            enableBackgroundCursorControl()
            if !systemCursorHidden {
                _ = CGDisplayHideCursor(CGMainDisplayID())
                systemCursorHidden = true
            } else if isSystemCursorVisible() {
                _ = CGDisplayShowCursor(CGMainDisplayID())
                _ = CGDisplayHideCursor(CGMainDisplayID())
            }
        } else if systemCursorHidden {
            _ = CGDisplayShowCursor(CGMainDisplayID())
            systemCursorHidden = false
        }
    }

    private func updateTopBarHover() {
        guard let screen = NSScreen.main ?? NSScreen.screens.first else { return }
        let distFromTop = screen.frame.maxY - NSEvent.mouseLocation.y
        if !state.topBarHoverVisible && distFromTop <= 42 {
            state.topBarHoverVisible = true
        } else if state.topBarHoverVisible && distFromTop > 104 {
            state.topBarHoverVisible = false
        }
    }

    private func noteHumanInput() {
        let now = Date().timeIntervalSinceReferenceDate
        guard now - lastAIUpdateTime > 0.45 else { return }
        setSystemCursorHidden(false)
        updateTopBarHover()
        if !state.humanMouseActive {
            state.humanMouseActive = true
        }
        humanIdleTask?.cancel()
        humanIdleTask = Task { @MainActor [weak self] in
            try? await Task.sleep(for: .seconds(2.5))
            guard !Task.isCancelled, let self else { return }
            self.state.humanMouseActive = false
        }
    }

    func updateAICursor(globalTopLeftPoint: CGPoint, animated: Bool = true, mode: FreefallCursorMode? = nil) {
        syncFrame()
        let panelFrame = overlayPanel.frame
        let screenHeight = (NSScreen.main ?? NSScreen.screens.first)?.frame.height ?? panelFrame.height
        let localX = globalTopLeftPoint.x - panelFrame.minX
        let cocoaY = screenHeight - globalTopLeftPoint.y
        let localY = panelFrame.maxY - cocoaY
        let clampedX = max(2, min(max(2, panelFrame.width - 6), localX))
        let clampedY = max(2, min(max(2, panelFrame.height - 6), localY))
        lastAIUpdateTime = Date().timeIntervalSinceReferenceDate
        state.lastGlobalCursorPoint = globalTopLeftPoint
        humanIdleTask?.cancel()
        state.humanMouseActive = false
        setSystemCursorHidden(true)
        state.cursorAnimated = animated
        if let mode {
            state.cursorMode = mode
        }
        state.cursorPoint = CGPoint(x: clampedX, y: clampedY)
    }

    func setCursorMode(_ mode: FreefallCursorMode, autoResetSeconds: Double? = nil) {
        state.cursorMode = mode
        resetCursorModeTask?.cancel()
        if let seconds = autoResetSeconds, seconds > 0 {
            resetCursorModeTask = Task { @MainActor [weak self] in
                try? await Task.sleep(for: .seconds(seconds))
                guard !Task.isCancelled, let self else { return }
                self.state.cursorMode = .pointer
            }
        }
    }

    func pulseClick() {
        state.cursorMode = .click
        state.clickPulse = true
        clickPulseTask?.cancel()
        clickPulseTask = Task { @MainActor [weak self] in
            try? await Task.sleep(for: .milliseconds(180))
            guard !Task.isCancelled, let self else { return }
            self.state.clickPulse = false
        }
        setCursorMode(.click, autoResetSeconds: 0.45)
    }

    func setActivePointerVisible(_ visible: Bool) {
        state.activePointerVisible = visible
    }

    func setCaptureHidden(_ hidden: Bool) {
        overlayPanel.alphaValue = hidden ? 0.0 : 1.0
    }

    func showCorner() {
        syncFrame()
    }

    func updateStatus(stateLabel: String, goal: String?, step: Int?, day: String?, crashes: Int?) {
        state.stateLabel = stateLabel.uppercased()
        if let goal, !goal.isEmpty { state.goal = String(goal.prefix(80)) }
        if let step { state.step = max(0, step) }
        if let day, !day.isEmpty { state.dayLabel = String(day.prefix(16)) }
        if let crashes { state.crashes = max(0, crashes) }
        state.reloadRunStartDate()
        syncFrame()
    }

    func showThought(_ text: String, durationSeconds: Double = 3.2) {
        let trimmed = text.trimmingCharacters(in: .whitespacesAndNewlines)
        guard !trimmed.isEmpty else { return }
        let clipped = String(trimmed.prefix(150))
        if !(state.thoughtVisible && state.thought == clipped) {
            state.thought = clipped
            state.thoughtVisible = true
            syncFrame()
        }
        hideThoughtTask?.cancel()
        let clamped = max(1.5, min(60.0, durationSeconds))
        hideThoughtTask = Task { @MainActor [weak self] in
            try? await Task.sleep(for: .seconds(clamped))
            guard !Task.isCancelled, let self else { return }
            self.state.thoughtVisible = false
        }
    }

    private func syncFrame() {
        guard let screen = NSScreen.main ?? NSScreen.screens.first else { return }
        overlayPanel.setFrame(screen.visibleFrame, display: true)
        overlayPanel.orderFrontRegardless()
    }
}


@MainActor
enum FreefallNativeActions {
    struct SystemDialogButton {
        let title: String
        let center: CGPoint
        let element: AXUIElement
    }

    struct NotificationBanner {
        let text: String
        let center: CGPoint
        let element: AXUIElement
        let isSystemDialog: Bool
        let fallbackDismissPoint: CGPoint?
        let fallbackAllowPoint: CGPoint?

        init(
            text: String,
            center: CGPoint,
            element: AXUIElement,
            isSystemDialog: Bool = false,
            fallbackDismissPoint: CGPoint? = nil,
            fallbackAllowPoint: CGPoint? = nil
        ) {
            self.text = text
            self.center = center
            self.element = element
            self.isSystemDialog = isSystemDialog
            self.fallbackDismissPoint = fallbackDismissPoint
            self.fallbackAllowPoint = fallbackAllowPoint
        }
    }

    private static func stringAttr(_ element: AXUIElement, _ attr: CFString) -> String {
        var valueRef: CFTypeRef?
        guard AXUIElementCopyAttributeValue(element, attr, &valueRef) == .success,
              let text = valueRef as? String else { return "" }
        return text.trimmingCharacters(in: .whitespacesAndNewlines)
    }

    private static func centerOfElement(_ element: AXUIElement) -> CGPoint? {
        var posRef: CFTypeRef?
        var sizeRef: CFTypeRef?
        guard AXUIElementCopyAttributeValue(element, kAXPositionAttribute as CFString, &posRef) == .success,
              AXUIElementCopyAttributeValue(element, kAXSizeAttribute as CFString, &sizeRef) == .success,
              let posVal = posRef,
              let sizeVal = sizeRef else { return nil }
        var point = CGPoint.zero
        var size = CGSize.zero
        guard AXValueGetValue(posVal as! AXValue, .cgPoint, &point),
              AXValueGetValue(sizeVal as! AXValue, .cgSize, &size),
              size.width > 10, size.height > 10 else { return nil }
        return CGPoint(x: point.x + size.width * 0.5, y: point.y + size.height * 0.5)
    }

    private static func collectTexts(_ element: AXUIElement, depth: Int = 0) -> [String] {
        if depth > 4 { return [] }
        var out: [String] = []
        let role = stringAttr(element, kAXRoleAttribute as CFString)
        if role == kAXStaticTextRole as String {
            let val = stringAttr(element, kAXValueAttribute as CFString)
            if !val.isEmpty { out.append(val) }
        }
        var kidsRef: CFTypeRef?
        if AXUIElementCopyAttributeValue(element, kAXChildrenAttribute as CFString, &kidsRef) == .success,
           let kids = kidsRef as? [AXUIElement] {
            for kid in kids.prefix(12) {
                out.append(contentsOf: collectTexts(kid, depth: depth + 1))
            }
        }
        return out
    }

    private static func findBanners(_ element: AXUIElement, depth: Int = 0) -> [NotificationBanner] {
        if depth > 6 { return [] }
        var found: [NotificationBanner] = []
        let subrole = stringAttr(element, kAXSubroleAttribute as CFString)
        if subrole == "AXNotificationCenterAlert" || subrole == "AXNotificationCenterBanner" {
            var text = stringAttr(element, kAXDescriptionAttribute as CFString)
            if text.isEmpty {
                text = collectTexts(element).joined(separator: " | ")
            }
            if text.isEmpty { text = "macOS Notification" }
            let screenW = (NSScreen.main ?? NSScreen.screens.first)?.frame.width ?? 1470
            let center = centerOfElement(element) ?? CGPoint(x: screenW - 180, y: 62)
            found.append(NotificationBanner(text: String(text.prefix(180)), center: center, element: element))
            return found
        }
        var kidsRef: CFTypeRef?
        if AXUIElementCopyAttributeValue(element, kAXChildrenAttribute as CFString, &kidsRef) == .success,
           let kids = kidsRef as? [AXUIElement] {
            for kid in kids.prefix(24) {
                found.append(contentsOf: findBanners(kid, depth: depth + 1))
            }
        }
        return found
    }

    private static func collectButtons(_ element: AXUIElement, depth: Int = 0) -> [SystemDialogButton] {
        if depth > 5 { return [] }
        var buttons: [SystemDialogButton] = []
        let role = stringAttr(element, kAXRoleAttribute as CFString)
        if role == kAXButtonRole as String {
            var title = stringAttr(element, kAXTitleAttribute as CFString)
            if title.isEmpty {
                title = stringAttr(element, kAXDescriptionAttribute as CFString)
            }
            if !title.isEmpty, let center = centerOfElement(element) {
                buttons.append(SystemDialogButton(title: title, center: center, element: element))
            }
            return buttons
        }
        var kidsRef: CFTypeRef?
        if AXUIElementCopyAttributeValue(element, kAXChildrenAttribute as CFString, &kidsRef) == .success,
           let kids = kidsRef as? [AXUIElement] {
            for kid in kids.prefix(20) {
                buttons.append(contentsOf: collectButtons(kid, depth: depth + 1))
            }
        }
        return buttons
    }

    static func visibleSystemDialogs() -> [NotificationBanner] {
        let dialogOwners: Set<String> = [
            "CoreLocationAgent",
            "UserNotificationCenter",
            "CoreServicesUIAgent",
            "universalAccessAuthWarn",
            "SecurityAgent",
        ]
        var dialogs: [NotificationBanner] = []
        var seenPids: Set<Int32> = []
        let options: CGWindowListOption = [.optionOnScreenOnly, .excludeDesktopElements]
        guard let windowList = CGWindowListCopyWindowInfo(options, kCGNullWindowID) as? [[String: Any]] else {
            return dialogs
        }
        for info in windowList {
            let owner = info[kCGWindowOwnerName as String] as? String ?? ""
            guard dialogOwners.contains(owner) else { continue }
            guard let pid = info[kCGWindowOwnerPID as String] as? Int32, pid > 0 else { continue }
            let bounds = info[kCGWindowBounds as String] as? [String: Any] ?? [:]
            let width = bounds["Width"] as? Double ?? 0
            let height = bounds["Height"] as? Double ?? 0
            guard width >= 150, height >= 80 else { continue }
            if seenPids.contains(pid) { continue }
            seenPids.insert(pid)
            let originX = bounds["X"] as? Double ?? 530
            let originY = bounds["Y"] as? Double ?? 120
            let fallbackCenter = CGPoint(x: originX + width * 0.5, y: originY + height * 0.5)
            let dismissPt = CGPoint(x: originX + width * 0.36, y: originY + height - 106)
            let allowPt = CGPoint(x: originX + width * 0.64, y: originY + height - 106)
            let axApp = AXUIElementCreateApplication(pid)
            var winsRef: CFTypeRef?
            let targets: [AXUIElement]
            if AXUIElementCopyAttributeValue(axApp, kAXWindowsAttribute as CFString, &winsRef) == .success,
               let wins = winsRef as? [AXUIElement], !wins.isEmpty {
                targets = wins
            } else {
                targets = [axApp]
            }
            let primaryTarget = targets[0]
            let buttons = collectButtons(primaryTarget)
            let texts = collectTexts(primaryTarget)
            let summaryText = texts.isEmpty ? "\(owner) system prompt" : texts.joined(separator: " ").trimmingCharacters(in: .whitespacesAndNewlines)
            let buttonList = buttons.isEmpty ? "Don't Allow / Allow" : buttons.map { $0.title }.joined(separator: ", ")
            let label = "SYSTEM_DIALOG (\(owner)): \(summaryText.prefix(120)) [Buttons: \(buttonList)]"
            let center = centerOfElement(primaryTarget) ?? buttons.first?.center ?? fallbackCenter
            dialogs.append(
                NotificationBanner(
                    text: String(label.prefix(240)),
                    center: center,
                    element: primaryTarget,
                    isSystemDialog: true,
                    fallbackDismissPoint: dismissPt,
                    fallbackAllowPoint: allowPt
                )
            )
        }
        return dialogs
    }

    static func visibleNotifications() -> [NotificationBanner] {
        let systemDialogs = visibleSystemDialogs()
        let apps = NSRunningApplication.runningApplications(withBundleIdentifier: "com.apple.notificationcenterui")
        var banners: [NotificationBanner] = []
        for app in apps {
            let axApp = AXUIElementCreateApplication(app.processIdentifier)
            var winsRef: CFTypeRef?
            guard AXUIElementCopyAttributeValue(axApp, kAXWindowsAttribute as CFString, &winsRef) == .success,
                  let wins = winsRef as? [AXUIElement] else { continue }
            for win in wins {
                banners.append(contentsOf: findBanners(win))
            }
        }
        return systemDialogs + banners
    }

    private static let syntheticEventSource = CGEventSource(stateID: .privateState)

    private static func tagSynthetic(_ event: CGEvent?) {
        event?.setIntegerValueField(.eventSourceUserData, value: SKYFALL_EVENT_TAG)
    }

    static func releaseModifierKeys() {
        let modCodes: [CGKeyCode] = [55, 54, 56, 60, 58, 61, 59, 62]
        for code in modCodes {
            if let up = CGEvent(keyboardEventSource: nil, virtualKey: code, keyDown: false) {
                up.flags = []
                tagSynthetic(up)
                up.post(tap: .cghidEventTap)
            }
        }
    }

    private static func postMouseClick(at point: CGPoint, hud: FreefallHUDController? = nil) {
        let start = hud?.state.lastGlobalCursorPoint ?? CGEvent(source: nil)?.location ?? point
        let distance = hypot(point.x - start.x, point.y - start.y)
        if distance > 6 {
            let steps = max(12, min(18, Int(distance / 36.0)))
            for step in 1...steps {
                let progress = CGFloat(step) / CGFloat(steps)
                let eased = progress * progress * (3.0 - 2.0 * progress)
                let pos = CGPoint(
                    x: start.x + (point.x - start.x) * eased,
                    y: start.y + (point.y - start.y) * eased
                )
                let move = CGEvent(mouseEventSource: syntheticEventSource, mouseType: .mouseMoved, mouseCursorPosition: pos, mouseButton: .left)
                move?.flags = []
                tagSynthetic(move)
                move?.post(tap: .cghidEventTap)
                hud?.updateAICursor(globalTopLeftPoint: pos, animated: false)
                if step < steps { Thread.sleep(forTimeInterval: 0.014) }
            }
        }
        hud?.updateAICursor(globalTopLeftPoint: point, animated: false)
        guard let down = CGEvent(mouseEventSource: syntheticEventSource, mouseType: .leftMouseDown, mouseCursorPosition: point, mouseButton: .left),
              let up = CGEvent(mouseEventSource: syntheticEventSource, mouseType: .leftMouseUp, mouseCursorPosition: point, mouseButton: .left) else { return }
        down.flags = []
        up.flags = []
        tagSynthetic(down)
        tagSynthetic(up)
        down.post(tap: .cghidEventTap)
        Thread.sleep(forTimeInterval: 0.025)
        up.post(tap: .cghidEventTap)
    }

    private static func postKey(code: CGKeyCode, flags: CGEventFlags = []) {
        guard let down = CGEvent(keyboardEventSource: syntheticEventSource, virtualKey: code, keyDown: true),
              let up = CGEvent(keyboardEventSource: syntheticEventSource, virtualKey: code, keyDown: false) else { return }
        down.flags = flags
        up.flags = []
        tagSynthetic(down)
        tagSynthetic(up)
        down.post(tap: .cghidEventTap)
        Thread.sleep(forTimeInterval: flags.isEmpty ? 0.008 : 0.015)
        up.post(tap: .cghidEventTap)
    }

    private static func postChar(_ ch: Character) {
        if ch == "\n" || ch == "\r" {
            postKey(code: 36, flags: [])
            return
        }
        if ch == "\t" {
            postKey(code: 48, flags: [])
            return
        }
        let utf16 = Array(String(ch).utf16)
        guard let down = CGEvent(keyboardEventSource: syntheticEventSource, virtualKey: 0, keyDown: true),
              let up = CGEvent(keyboardEventSource: syntheticEventSource, virtualKey: 0, keyDown: false) else { return }
        down.flags = []
        up.flags = []
        utf16.withUnsafeBufferPointer { buffer in
            guard let base = buffer.baseAddress else { return }
            down.keyboardSetUnicodeString(stringLength: buffer.count, unicodeString: base)
            up.keyboardSetUnicodeString(stringLength: buffer.count, unicodeString: base)
        }
        tagSynthetic(down)
        tagSynthetic(up)
        down.post(tap: .cghidEventTap)
        up.post(tap: .cghidEventTap)
    }

    private static func pressCloseButton(_ element: AXUIElement, depth: Int = 0) -> Bool {
        if depth > 4 { return false }
        var actionsRef: CFArray?
        if AXUIElementCopyActionNames(element, &actionsRef) == .success,
           let actions = actionsRef as? [String] {
            for act in actions where act.lowercased().contains("close") || act.lowercased().contains("clear") || act.lowercased().contains("dismiss") {
                if AXUIElementPerformAction(element, act as CFString) == .success {
                    return true
                }
            }
        }
        let role = stringAttr(element, kAXRoleAttribute as CFString)
        let title = (stringAttr(element, kAXTitleAttribute as CFString) + " " + stringAttr(element, kAXDescriptionAttribute as CFString)).lowercased()
        if role == kAXButtonRole as String && (title.contains("close") || title.contains("clear") || title.contains("dismiss")) {
            if AXUIElementPerformAction(element, kAXPressAction as CFString) == .success {
                return true
            }
        }
        var kidsRef: CFTypeRef?
        if AXUIElementCopyAttributeValue(element, kAXChildrenAttribute as CFString, &kidsRef) == .success,
           let kids = kidsRef as? [AXUIElement] {
            for kid in kids.prefix(12) {
                if pressCloseButton(kid, depth: depth + 1) { return true }
            }
        }
        return false
    }

    static func handleNotification(action: String, hud: FreefallHUDController) async -> AgentReply {
        let lowerAction = action.lowercased().trimmingCharacters(in: .whitespacesAndNewlines)
        let banners = visibleNotifications()
        guard let banner = banners.first else {
            if lowerAction == "dismiss" {
                let proc = Process()
                proc.executableURL = URL(fileURLWithPath: "/usr/bin/killall")
                proc.arguments = ["NotificationCenter"]
                try? proc.run()
                proc.waitUntilExit()
                return AgentReply("Cleared macOS notification center.")
            }
            return AgentReply("No visible macOS notification banners right now.")
        }
        if banner.isSystemDialog {
            let buttons = collectButtons(banner.element)
            let wantAllow = (lowerAction == "open" || lowerAction == "allow")
            let chosen: SystemDialogButton?
            if wantAllow {
                chosen = buttons.first { button in
                    let lowered = button.title.lowercased()
                    return (lowered.contains("allow") && !lowered.contains("don't") && !lowered.contains("don\u{2019}t"))
                        || lowered == "ok"
                        || lowered.contains("continue")
                        || lowered.contains("open")
                        || lowered.contains("enable")
                        || lowered == "yes"
                } ?? buttons.last
            } else {
                chosen = buttons.first { button in
                    let lowered = button.title.lowercased()
                    return lowered.contains("don't allow")
                        || lowered.contains("don\u{2019}t allow")
                        || lowered.contains("cancel")
                        || lowered.contains("not now")
                        || lowered.contains("close")
                        || lowered.contains("deny")
                        || lowered == "no"
                } ?? buttons.first
            }
            guard let targetButton = chosen else {
                let fallbackPoint = wantAllow ? (banner.fallbackAllowPoint ?? banner.center) : (banner.fallbackDismissPoint ?? banner.center)
                hud.updateAICursor(globalTopLeftPoint: fallbackPoint)
                try? await Task.sleep(for: .milliseconds(160))
                postMouseClick(at: fallbackPoint, hud: hud)
                try? await Task.sleep(for: .milliseconds(250))
                return AgentReply("Clicked fallback position on system dialog: \(banner.text)")
            }
            hud.updateAICursor(globalTopLeftPoint: targetButton.center)
            try? await Task.sleep(for: .milliseconds(160))
            _ = AXUIElementPerformAction(targetButton.element, kAXPressAction as CFString)
            try? await Task.sleep(for: .milliseconds(220))
            if !visibleSystemDialogs().isEmpty {
                postMouseClick(at: targetButton.center, hud: hud)
                try? await Task.sleep(for: .milliseconds(220))
            }
            return AgentReply("Clicked '\(targetButton.title)' on system dialog: \(banner.text)")
        }
        hud.updateAICursor(globalTopLeftPoint: banner.center)
        try? await Task.sleep(for: .milliseconds(160))
        if lowerAction == "open" {
            postMouseClick(at: banner.center, hud: hud)
            return AgentReply("Opened notification: \(banner.text)")
        }
        _ = pressCloseButton(banner.element)
        try? await Task.sleep(for: .milliseconds(250))
        if !visibleNotifications().isEmpty {
            let proc = Process()
            proc.executableURL = URL(fileURLWithPath: "/usr/bin/killall")
            proc.arguments = ["NotificationCenter"]
            try? proc.run()
            proc.waitUntilExit()
        }
        return AgentReply("Dismissed notification: \(banner.text)")
    }

    static func humanType(
        text: String,
        normX: Double?,
        normY: Double?,
        clearFirst: Bool,
        submit: Bool,
        saveAfter: Bool,
        charsPerSec: Double,
        hud: FreefallHUDController
    ) async -> AgentReply {
        let clipped = String(text.prefix(1400))
        let targetPoint: CGPoint?
        if let nx = normX, let ny = normY, nx >= 0, ny >= 0 {
            targetPoint = FreefallVisionEngine.shared.logicalPoint(normX: nx, normY: ny)
        } else {
            targetPoint = nil
        }

        let previousLabel = hud.state.stateLabel
        hud.state.stateLabel = "TYPING"
        hud.setCursorMode(.type)
        if let pt = targetPoint {
            postMouseClick(at: pt, hud: hud)
            try? await Task.sleep(for: .milliseconds(80))
            if (normY ?? 1.0) < 0.12 {
                postKey(code: 37, flags: .maskCommand) // Cmd+L for browser address bar
                try? await Task.sleep(for: .milliseconds(80))
            }
        }
        if clearFirst {
            postKey(code: 0, flags: .maskCommand) // Cmd+A
            try? await Task.sleep(for: .milliseconds(45))
            postKey(code: 51) // Delete
            try? await Task.sleep(for: .milliseconds(45))
        }

        let clampedRate = max(25.0, min(220.0, charsPerSec))
        let delayUs = UInt64((1_000_000.0 / clampedRate))
        for ch in clipped {
            postChar(ch)
            if delayUs > 0 {
                try? await Task.sleep(for: .microseconds(delayUs))
            }
        }

        if submit {
            try? await Task.sleep(for: .milliseconds(60))
            postKey(code: 36) // Return
        }
        if saveAfter {
            try? await Task.sleep(for: .milliseconds(100))
            postKey(code: 1, flags: .maskCommand) // Cmd+S
            try? await Task.sleep(for: .milliseconds(120))
        }
        hud.setCursorMode(.pointer)
        hud.state.stateLabel = previousLabel == "TYPING" ? "AWAKE" : previousLabel
        return AgentReply("Typed \(clipped.count) chars visibly.")
    }
}
