"""Exercise the published (revision-stamped) controls and worker in a real browser."""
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
