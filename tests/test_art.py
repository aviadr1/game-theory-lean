"""Card art validation: catalog/<Game>/<Name>.svg must be small and self-contained."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import catalog
from catalog import validate_art

GOOD = ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 200 200"><title>Nim</title>'
        '<circle cx="100" cy="100" r="40" fill="#c9441b"/></svg>')


class ArtTests(unittest.TestCase):
    def check(self, body: str) -> list[str]:
        with tempfile.TemporaryDirectory(dir=catalog.ROOT) as d:
            path = Path(d) / "Art.svg"
            path.write_text(body, encoding="utf-8")
            return validate_art(path)

    def test_good_art_passes(self):
        self.assertEqual(self.check(GOOD), [])

    def test_internal_gradient_reference_passes(self):
        body = GOOD.replace('fill="#c9441b"', 'fill="url(#g)"').replace(
            "<title>", '<defs><linearGradient id="g"/></defs><title>')
        self.assertEqual(self.check(body), [])

    def test_rejects_unsafe_or_malformed_art(self):
        cases = {
            "script": GOOD.replace("<title>", "<script>alert(1)</script><title>"),
            "handler": GOOD.replace("<circle", '<circle onclick="x()"'),
            "external link": GOOD.replace("<circle", '<a href="https://example.org"><circle').replace("</svg>", "</a></svg>"),
            "external image": GOOD.replace("<circle", '<image href="https://example.org/x.png"/><circle'),
            "external url()": GOOD.replace('fill="#c9441b"', 'fill="url(https://example.org/x)"'),
            "foreignObject": GOOD.replace("<circle", "<foreignObject/><circle"),
            "wrong viewBox": GOOD.replace("0 0 200 200", "0 0 24 24"),
            "no title": GOOD.replace("<title>Nim</title>", ""),
            "not svg": "<html/>",
            "malformed": GOOD[:-6],
            "too large": GOOD.replace("</svg>", "<!--" + "x" * 40_000 + "--></svg>"),
        }
        for name, body in cases.items():
            with self.subTest(name):
                self.assertTrue(self.check(body))


if __name__ == "__main__":
    unittest.main()
