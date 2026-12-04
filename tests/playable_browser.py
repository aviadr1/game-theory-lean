"""Exercise the published (revision-stamped) controls and worker in a real browser."""
import json
import os
import sys
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Thread

from playwright.sync_api import expect, sync_playwright

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from stage_pages import stage


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


def check(page, base):
    errors = []
    workers = []
    page.on("pageerror", lambda error: errors.append(str(error)))
    page.on("worker", lambda worker: workers.append(worker.url))
    page.goto(base + "?game=Nim#ladder")
    mirror = page.locator('[data-id="Nim/TwoEqualHeaps"]')
    mirror.get_by_role("button", expanded=False).click()
    mirror.get_by_role("link", name="Play this position").click()
    piles = page.locator("#board-cells span")
    expect(piles).to_have_text(["Pile 1 · 4", "Pile 2 · 4"])
    expect(page.locator("#room-intro")).to_contain_text("two equal heaps")
    page.get_by_role("button", name="Take 2 from pile 1", exact=True).click()
    expect(piles).to_have_text(["Pile 1 · 2", "Pile 2 · 2"])
    page.locator("#restart-game").click()
    expect(piles).to_have_text(["Pile 1 · 4", "Pile 2 · 4"])
    page.reload()
    expect(piles).to_have_text(["Pile 1 · 4", "Pile 2 · 4"])
    page.select_option("#game-choice", "takeaway")
    page.select_option("#game-choice", "nim")
    expect(piles).to_have_text(["Pile 1 · 3", "Pile 2 · 4", "Pile 3 · 5"])
    assert "challenge=" not in page.url

    setups = json.loads((ROOT / "site/challenge-setups.json").read_text())
    catalog = json.loads((ROOT / "site/catalog.json").read_text())
    links = {p["id"]: p["play"] for p in catalog["problems"]}
    game_ids = page.locator("#game-choice option").evaluate_all("options => options.map(o => o.value)")
    for pid, setup in setups.items():
        assert setup["game"] in game_ids and setup["prompt"].strip(), pid
        assert links[pid] == f"games.html?game={setup['game']}&challenge={pid}", pid
        page.goto(base + links[pid])
        expect(page.locator("#game-choice")).to_have_value(setup["game"])
        expect(page.locator("#room-intro")).to_have_text(setup["prompt"])
        if setup["game"] != "gobblers":
            expect(page.locator("#whose-turn")).not_to_be_empty()

    page.goto(base + links["CapSet/Dim7UpperBound"])
    expect(page.locator("#whose-turn")).to_have_text("Verified cap of 180 points")
    page.get_by_role("textbox", name="Candidate points").fill("0000000 0000001 0000002")
    page.get_by_role("button", name="Check construction").click()
    expect(page.locator("#board-description")).to_contain_text("Line found")
    page.goto(base + links["Sprouts/Sprouts63"])
    expect(page.get_by_role("img", name="Sprouts paper: 63 spots, 0 lines drawn, 189 lives left.")).to_be_visible()
    page.locator("#strategy summary").click()
    expect(page.locator("#hint-text")).to_contain_text("This position is open")
    page.goto(base + links["RockPaperScissors/UniqueEquilibrium"])
    expect(page.locator("#board-description")).to_contain_text("Rock 2/4")
    page.get_by_role("button", name="Paper", exact=True).click()
    expect(page.locator("#last-action")).to_contain_text("1/4 per round")
    page.goto(base + links["UnstableUnicorns/SuperNeighWar"])
    page.get_by_role("button", name="Play a final counter (1 left)").click()
    expect(page.locator("#board-description")).to_contain_text("is cancelled")
    page.goto(base + links["Hanabi/TwoPlayerOptimalScore"])
    expect(page.locator(".bs-info")).to_contain_text("clue tokens 8/8")
    expect(page.locator(".bs-info")).to_contain_text("deck 40")
    page.goto(base + links["Saboteur/Deduction"])
    expect(page.locator(".td-log li")).to_have_count(8)
    page.goto(base + links["RubiksCube/PocketGodsNumber"])
    page.locator("#strategy summary").click()
    expect(page.locator("#hint-text")).to_contain_text("Optimal: 11 more turns")

    # Use the merged release records so updating a film URL or title also exercises its new link.
    gobblers = next(p for p in catalog["problems"] if p["id"] == "GobbletGobblers/OptimalWinPly")
    page.goto(base + "#film/" + gobblers["id"])
    screening = page.locator('[id="film/GobbletGobblers/OptimalWinPly"]')
    for video in gobblers["videos"]:
        expect(screening.get_by_role("link", name=video["title"], exact=True)).to_have_attribute("href", video["url"])
    expect(screening.get_by_role("link", name="Read the proof")).to_have_attribute("href",
        "https://github.com/aviadr1/game-theory-lean/blob/main/Solutions/GobbletGobblers/OptimalWinPly.lean")
    # Keep the CI browser offline with respect to the media host.
    page.route("https://www.youtube-nocookie.com/**", lambda route: route.fulfill(body=""))
    screening.get_by_role("link", name="Play this position").click()
    panel = page.locator("#room-films")
    panel.locator("summary").click()
    expect(panel.locator(".film-watch")).to_have_count(len(gobblers["videos"]))
    page.locator("#gob-hint").click()
    hint = page.locator("#gob-hint-text").inner_text()
    panel.locator(".film-watch").first.click()
    expect(page.get_by_role("dialog")).to_be_visible()
    expect(page.get_by_role("dialog").get_by_role("link", name="Watch on YouTube")).to_have_attribute(
        "href", gobblers["videos"][0]["url"])
    page.keyboard.press("Escape")
    expect(page.get_by_role("dialog")).to_have_count(0)
    expect(page.locator("#gob-hint-text")).to_have_text(hint)
    filmed_rooms = {p["play"].split("game=", 1)[1].split("&")[0] for p in catalog["problems"]
                    if p["videos"] and p["play"] and "game=" in p["play"]}
    other_room = next(g for g in game_ids if g not in filmed_rooms)
    page.select_option("#game-choice", other_room)
    expect(panel).to_be_hidden()
    page.goto(base + links["GobbletGobblers/OptimalWinPly"])
    expect(page.get_by_role("radio", name="Me", exact=True)).to_be_checked()
    expect(page.locator("#gob-grid .gob-piece")).to_have_count(0)
    page.goto(base + links["MNK/CornerFork"])
    expect(page.locator("#board-cells button")).to_have_count(9)
    assert page.locator("#board-cells button").all_text_contents() == ["X", "O", "", "", "X", "", "", "", "O"]
    page.goto(base + links["RubiksCube/PreserveCrossEdge"])
    page.get_by_role("button", name="Front face half turn").click()
    expect(page.locator("#whose-turn")).to_have_text("Solved, edge never moved!")
    page.goto(base + links["Chess/KQKMateIn10"])
    expect(page.locator("#whose-turn")).to_have_text("Your move · 10 left")
    squares = page.locator(".chess-sq:has(.chess-piece)")
    initial = squares.evaluate_all("squares => squares.map(s => s.getAttribute('aria-label'))")
    page.locator("#restart-game").click()
    expect(page.locator("#whose-turn")).to_have_text("Your move · 10 left")
    assert len(initial) == 3
    assert initial == squares.evaluate_all("squares => squares.map(s => s.getAttribute('aria-label'))")
    page.goto(base + links["SylverCoinage/Opening16"])
    expect(page.locator("#whose-turn")).to_have_text("Your turn · Player 2")
    expect(page.locator("#board-description")).to_contain_text("Named: 16.")
    expect(page.locator('#board-cells [data-cell="31"]')).to_have_attribute("aria-disabled", "true")
    page.goto(base + "games.html?game=takeaway&challenge=Nim/TwoEqualHeaps")
    expect(page.locator("#room-intro")).to_contain_text("unavailable")
    expect(piles).to_have_text(["Pile 1 · 13"])
    page.goto(base)
    page.get_by_role("link", name="Play Gobblers").click()
    expect(page.locator("#game-choice")).to_have_value("gobblers")
    expect(page.locator("#gob-grid .gob-piece")).to_have_count(1)
    page.get_by_role("radio", name="Me", exact=True).check()
    page.get_by_role("button", name="Reveal a move").click()
    expect(page.locator("#gob-hint-text")).to_contain_text("Proved move")
    page.locator(".gob-hint").click()
    expect(page.locator("#gob-history li")).to_have_count(2)
    page.get_by_role("button", name="Undo my turn").click()
    expect(page.locator("#gob-grid .gob-piece")).to_have_count(0)
    page.goto(base + "#station-ttt")
    expect(page.locator("#game-choice")).to_have_value("corner-fork")
    expect(page.locator('#board-cells [data-owner="1"]')).to_have_count(2)
    page.goto(base + "games.html?game=drop")
    cells = page.locator("#board-cells button")
    expect(cells).to_have_count(42)
    page.select_option("#opponent", "friend")
    cells.nth(0).click()
    expect(cells.nth(35)).to_have_attribute("data-owner", "1")
    cells.nth(0).click()
    expect(cells.nth(28)).to_have_attribute("data-owner", "-1")
    page.locator("#strategy summary").click()
    expect(page.locator("#hint-text")).to_contain_text("search")
    assert any("board-worker.mjs?v=browser-test" in url for url in workers)

    page.select_option("#game-choice", "reversi")
    expect(cells).to_have_count(64)
    page.select_option("#opponent", "computer")
    page.select_option("#human-seat", "-1")
    expect(page.locator("#whose-turn")).to_have_text("Your turn")
    expect(page.locator("#board-description")).to_contain_text("Black ● 4 · White ○ 1")
    expect(page.locator("#last-action")).to_contain_text("Flipped")
    expect(page.locator(".last-disc")).to_have_count(1)
    expect(page.locator(".flipped-disc")).to_have_count(1)
    page.locator("#board-cells button:enabled").first.click()
    expect(page.locator("#whose-turn")).to_have_text("Your turn")
    page.select_option("#level", "practice")
    expect(page.locator("#whose-turn")).to_have_text("Your turn")
    page.locator("#strategy summary").click()
    expect(page.locator("#hint-text")).to_contain_text("3-turn search")

    page.select_option("#game-choice", "cap")
    for square in [0,4,8]:
        cells.nth(square).click()
    expect(page.locator("#whose-turn")).to_contain_text("A1 · B2 · C3")
    page.select_option("#game-choice", "sprouts")
    page.get_by_role("button", name="Second player", exact=True).click()
    page.get_by_role("button", name="Join A to B inside").click()
    expect(page.locator("#last-action")).to_contain_text("prediction held")
    page.select_option("#game-choice", "pennies")
    for i in [1,2]:
        page.get_by_role("button", name="Heads", exact=True).click()
        expect(page.locator("#series")).to_contain_text(f"After {i} round")
        page.locator("#restart-game").click()

    for option in page.locator("#game-choice option").evaluate_all("options => options.map(o => o.value)"):
        page.select_option("#game-choice", option)
        if option == "gobblers":
            expect(page.locator("#gob-lesson")).to_be_visible()
            expect(page.locator("#regular-table")).to_be_hidden()
        else:
            expect(page.locator("#match-purpose")).to_be_visible()
            expect(page.locator("#match-purpose")).not_to_be_empty()
    page.set_viewport_size({"width": 390, "height": 844})
    page.select_option("#game-choice", "reversi")
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
    assert not errors, errors


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        output = Path(tmp) / "site"
        stage(ROOT / "site", output, "browser-test")
        with ThreadingHTTPServer(("127.0.0.1", 0), partial(QuietHandler, directory=output)) as server:
            Thread(target=server.serve_forever, daemon=True).start()
            try:
                with sync_playwright() as pw:
                    with pw.chromium.launch(executable_path=os.environ.get("CHROMIUM_BIN")) as browser:
                        check(browser.new_page(reduced_motion="reduce"), f"http://127.0.0.1:{server.server_port}/")
            finally:
                server.shutdown()
    print("Published game and challenge controls passed in Chromium.")
