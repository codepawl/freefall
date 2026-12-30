<p align="center">
  <img src="assets/freefall_logo.png" alt="Freefall logo" width="112">
</p>

# Freefall

A local-first autonomous and interactive computer-use agent for macOS, built on Apple silicon and driven by any OpenAI-compatible local VLM/LLM server.

Forked from [PycKamil/skyfall](https://github.com/PycKamil/skyfall) (MIT License, copyright Kamil Pyć). OpenAI has Skydive, Kamil built Skyfall, so this fork is Freefall.

## What Freefall Adds

- **`--autonomous-sandbox` mode** (`swift/Sources/SkyfallApp/`): runs without stealing focus from your primary apps, keeps audio silent by default, and exposes a local control socket for the Python agent loop.
- **Persistent cursor tag and live thought HUD** (`FreefallHUD.swift`): shows the `Freefall` cursor label, live thought captions, and corner `AWAKE / SLEEPING / DREAMING` state overlay.
- **Vision grounding** (`FreefallVision.swift`): Set-of-Mark bounding boxes, OCR cues, and visual-diff detection to verify clicks and handle apps with sparse Accessibility trees.
- **Audio ears** (`FreefallAudioEars.swift`): optional local audio monitoring hook for the sandbox loop.
- **Autonomous local brain** (`scripts/freefall_brain.py`): goal planning, episodic memory, dream consolidation, mood/curiosity tracking, self-diagnosis, mistake avoidance, and safety guards (paywall sheet auto-cancel, account sign-in lockout guard, login-wall tab auto-close, personal app protection, VM protection, and remote-escape blocking).
- **Sandbox tests** (`swift/Tests/SkyfallSessionTests/FreefallSandboxTests.swift`): unit tests covering the autonomous sandbox additions.

## Requirements

- Apple silicon Mac running macOS 27 or later
- Swift 6 / Xcode Command Line Tools
- Accessibility and Screen Recording permissions granted to the built app
- Python 3.9+ (for `scripts/freefall_brain.py`)
- Any OpenAI-compatible local inference server (such as `llama-server` or `marrow_serve`)

## Quick Start

Build and test the macOS app:

```bash
cd swift
swift build -c release
swift test
```

Run the app in autonomous sandbox mode:

```bash
./swift/.build/release/SkyfallApp --autonomous-sandbox
```

Start the autonomous brain against your local OpenAI-compatible endpoint:

```bash
export FREEFALL_WORKSPACE="$HOME/FreefallWorkspace"
export FREEFALL_OWNER_NAME="Your Name"      # optional, used for local message logs
export FREEFALL_OWNER_EMAIL=""              # optional, enables Gmail Compose alerts when set

python3 scripts/freefall_brain.py \
  --brain-url http://127.0.0.1:8081/v1/chat/completions \
  --brain-model local-vlm \
  --workspace "$FREEFALL_WORKSPACE" \
  --output-dir "$HOME/freefall-run"
```

## License

MIT License. Preserves upstream copyright from [PycKamil/skyfall](https://github.com/PycKamil/skyfall) (`Copyright (c) 2026 Kamil Pyć`) alongside Freefall additions (`Copyright (c) 2026 CodePawl / Nguyen Xuan An`). See [LICENSE](LICENSE) for details.
