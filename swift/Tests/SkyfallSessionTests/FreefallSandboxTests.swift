import XCTest
@testable import SkyfallSession

final class FreefallSandboxTests: XCTestCase {
    func testAgentCallSupportsSayAndStatusTools() throws {
        let sayJSON = #"{"tool":"say","client":"Freefall","text":"Building a cursed frog game"}"#
        let sayCall = try JSONDecoder().decode(AgentCall.self, from: Data(sayJSON.utf8))
        XCTAssertEqual(sayCall.tool, .say)
        XCTAssertEqual(sayCall.text, "Building a cursed frog game")

        let statusJSON = #"{"tool":"status","client":"Freefall","state":"DREAMING","goal":"Dreaming logs","step":42,"day":"DAY 1","crashes":2}"#
        let statusCall = try JSONDecoder().decode(AgentCall.self, from: Data(statusJSON.utf8))
        XCTAssertEqual(statusCall.tool, .status)
        XCTAssertEqual(statusCall.state, "DREAMING")
        XCTAssertEqual(statusCall.step, 42)
        XCTAssertEqual(statusCall.day, "DAY 1")
        XCTAssertEqual(statusCall.crashes, 2)
    }

    func testAutonomousSandboxSettingsDefaults() {
        let settings = AgentSettings(
            isOn: true, access: .act, asksForEachApp: false,
            takesPictures: true, asksSecondOpinion: false, autonomousSandbox: true
        )
        XCTAssertTrue(settings.autonomousSandbox)
        XCTAssertTrue(settings.takesPictures)
        XCTAssertFalse(settings.asksForEachApp)
        XCTAssertFalse(settings.asksSecondOpinion)
    }
}
