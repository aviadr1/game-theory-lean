"""Exercise the same git-object comparisons as the trusted scope workflow."""
from contextlib import chdir
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from contribution_scope import check


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


class ScopeTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        cwd = chdir(directory.name)
        cwd.__enter__()
        self.addCleanup(cwd.__exit__, None, None, None)
        git("init", "-q")
        git("config", "user.name", "Test")
        git("config", "user.email", "test@example.invalid")
        self.base = self.commit({
            "catalog/Nim/Win.toml": 'status = "formalized"\n',
            "catalog/Nim/Old.toml": 'status = "solved"\n',
            "Problems/Nim/Old.lean": "import Games.Nim.Rules\n",
            "Solutions/Nim/Old.lean": "import Games.Nim.Certificate\n",
            "Games/Nim/Rules.lean": "-- rules\n",
            "Games/Nim/Certificate.lean": "import Games.Nim.Rules\n",
            "Games.lean": "import Games.Nim.Rules\n",
        })

    def commit(self, files):
        for name, body in files.items():
            path = Path(name)
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_text(body)
        git("add", ".")
        git("commit", "-qm", "fixture")
        return git("rev-parse", "HEAD")

    def test_one_of_each(self):
        cases = [
            ("formalization", "Hex", {"Games/Hex/Rules.lean": "-- rules", "Games.lean": "import Games.Nim.Rules\nimport Games.Hex.Rules\n"}),
            ("formalization", "Nim/New", {"Problems/Nim/New.lean": "-- claim", "catalog/Nim/New.toml": 'status="formalized"'}),
            ("solution", "Nim/Win", {"Solutions/Nim/Win.lean": "-- proof", "catalog/Nim/Win.toml": 'status="solved"', "Verify.lean": "-- generated"}),
            ("golf", "Nim/Old", {"Games/Nim/Certificate.lean": "-- smaller certificate"}),
            ("video", "Nim/Win", {"catalog/Nim/Win.toml": 'status="formalized"\n[[videos]]\nurl="https://example.org/1"', "site/catalog.json": "[]"}),
            ("tooling", "improve CI", {".github/workflows/tool.yml": "# workflow", "CONTRIBUTING.md": "usage"}),
        ]
        for kind, target, files in cases:
            with self.subTest(kind=kind, target=target):
                git("checkout", "-q", "--detach", self.base)
                result = check(f"[{kind}] {target}", self.base, self.commit(files))
                self.assertEqual(result.split()[0], kind)

    def test_reject_mixed_and_missing_purposes(self):
        video = '\n[[videos]]\nurl="https://example.org/1"'
        cases = [
            ("[solution] Nim/Win", {"Solutions/Nim/Win.lean": "p", "Solutions/Nim/Two.lean": "q"}),
            ("[solution] Nim/Win", {"Solutions/Nim/Win.lean": "p", "Problems/Nim/Win.lean": "weaker"}),
            ("[solution] Nim/Win", {"Solutions/Nim/Win.lean": "p", "catalog/Nim/Win.toml": 'status="solved"' + video}),
            ("[golf] Nim/Old", {"Solutions/Nim/Old.lean": "import Games.Nim.Rules\n", "Games/Nim/Rules.lean": "easier"}),
            ("[golf] Nim/Win", {"Solutions/Nim/Win.lean": "new"}),
            ("[solution] Nim/Old", {"Solutions/Nim/Old.lean": "shorter"}),
            ("[video] Nim/Win", {"catalog/Nim/Win.toml": 'status="formalized"' + video + video}),
            ("[video] Nim/Win", {"catalog/Nim/Win.toml": 'status="solved"' + video}),
            ("[formalization] Nim", {"Games/Nim/X.lean": "rules", "Games.lean": "import Games.Other.X\n"}),
            ("[tooling] do both", {"site/index.html": "site", "catalog/Nim/New.toml": 'title="new"'}),
            ("[golf] Nim/Old", {"PROBLEMS.md": "generated"}),
            ("[tooling] onboarding and playground", {"site/index.html": "game", ".github/ISSUE_TEMPLATE/game.yml": "intake"}),
            ("[tooling] [video] demo", {"site/index.html": "demo"}),
            ("No category", {"site/index.html": "demo"}),
        ]
        for title, files in cases:
            with self.subTest(title=title, files=list(files)):
                git("checkout", "-q", "--detach", self.base)
                with self.assertRaises(ValueError):
                    check(title, self.base, self.commit(files))

    def test_seed_adds_several_new_games(self):
        head = self.commit({
            "Games/Hex/Rules.lean": "-- rules", "Games/Go/Rules.lean": "-- rules",
            "Games.lean": "import Games.Nim.Rules\nimport Games.Hex.Rules\nimport Games.Go.Rules\n",
            "Problems/Hex/Win.lean": "-- claim", "Solutions/Hex/Win.lean": "-- proof",
            "catalog/Hex/Win.toml": 'status="solved"', "catalog/Go/Big.toml": 'status="proposed"',
            "PROBLEMS.md": "generated",
        })
        self.assertEqual(check("[seed] two new games", self.base, head), "seed two new games")

    def test_card_art_travels_with_its_challenge(self):
        svg = '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 200 200"><title>t</title></svg>'
        ok = [
            ("[formalization] Nim/New", {"Problems/Nim/New.lean": "-- claim", "catalog/Nim/New.toml": 'status="formalized"',
                                         "catalog/Nim/New.svg": svg}),
            ("[formalization] Nim/Win draw its card", {"catalog/Nim/Win.svg": svg}),
            ("[seed] art for every challenge", {"catalog/Nim/Win.svg": svg, "catalog/Nim/Old.svg": svg}),
        ]
        for title, files in ok:
            with self.subTest(title=title):
                git("checkout", "-q", "--detach", self.base)
                check(title, self.base, self.commit(files))
        git("checkout", "-q", "--detach", self.base)
        with self.assertRaises(ValueError):
            check("[formalization] Nim/Win", self.base, self.commit({"catalog/Nim/Old.svg": svg}))

    def test_seed_may_fill_guide_fields_of_existing_entries(self):
        head = self.commit({
            "catalog/Nim/Win.toml": 'status = "formalized"\nplay = "nim"\nplain = "Take stones."\nmath = "x"\n',
            "catalog/Nim/Old.toml": 'status = "solved"\nplay = "nim"\npurpose = "Mirror the move."\n',
        })
        self.assertEqual(check("[seed] explain every challenge", self.base, head), "seed explain every challenge")

    def test_seed_may_fill_guide_fields_of_a_filmed_entry(self):
        film = '[[videos]]\nurl="https://example.org/1"\n'
        filmed = self.commit({"catalog/Nim/Old.toml": 'status = "solved"\n' + film})
        head = self.commit({"catalog/Nim/Old.toml": 'status = "solved"\nplay = "nim"\n' + film +
                            '[setup]\nprompt = "Move first."\n'})
        self.assertEqual(check("[seed] positions", filmed, head), "seed positions")
        git("checkout", "-q", "--detach", filmed)
        recut = self.commit({"catalog/Nim/Old.toml": 'status = "solved"\n[[videos]]\nurl="https://example.org/2"\n'})
        with self.assertRaises(ValueError):
            check("[seed] positions", filmed, recut)

    def test_seed_cannot_change_existing_work(self):
        video = 'status="proposed"\n[[videos]]\nurl="https://example.org/1"'
        cases = [
            {"Problems/Nim/Old.lean": "weaker"},
            {"Games/Nim/Rules.lean": "-- different rules"},
            {"Solutions/Nim/Old.lean": "-- other proof"},
            {"catalog/Nim/Win.toml": 'status="solved"'},
            {"catalog/Nim/Win.toml": 'status="solved"\nplay="nim"'},
            {"catalog/Hex/New.toml": video},
            {"Games/Hex/Rules.lean": "-- rules", "scripts/catalog.py": "# tooling"},
            {"Games/Hex/Rules.lean": "-- rules", "README.md": "docs"},
            {"Games/Hex/Rules.lean": "-- rules", "Games.lean": "import Games.Hex.Rules\n"},
            {"Games/Hex/Rules.lean": "-- rules", "Games.lean": "import Games.Nim.Rules\nset_option x\n"},
        ]
        for files in cases:
            with self.subTest(files=list(files)):
                git("checkout", "-q", "--detach", self.base)
                with self.assertRaises(ValueError):
                    check("[seed] new games", self.base, self.commit(files))

    def test_rename_cannot_disguise_a_second_target(self):
        git("mv", "Solutions/Nim/Old.lean", "Solutions/Nim/New.lean")
        head = self.commit({"catalog/Nim/New.toml": 'status="solved"'})
        with self.assertRaisesRegex(ValueError, "Old.lean"):
            check("[solution] Nim/New", self.base, head)
