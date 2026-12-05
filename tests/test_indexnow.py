"""Which published pages a change touches, for IndexNow."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import catalog  # noqa: E402
import indexnow  # noqa: E402

SITE = indexnow.SITE_URL
IDS = {"Nim/Bouton", "Hex/NoDraws"}


class IndexNowTests(unittest.TestCase):
    def test_challenge_change_submits_its_page_and_the_summaries(self):
        urls = indexnow.urls_for_paths(["Solutions/Nim/Bouton.lean", "catalog/Nim/Bouton.toml", "PROBLEMS.md"], IDS)
        self.assertEqual(urls, [SITE, SITE + "c/", SITE + "llms.txt", SITE + "llms-full.txt", SITE + "c/Nim/Bouton/"])

    def test_guides_and_unpublished_files(self):
        self.assertEqual(indexnow.urls_for_paths(["docs/games/nim.md"], IDS), [SITE + "guides/"])
        self.assertEqual(indexnow.urls_for_paths(["Games/Nim/Rules.lean", "README.md"], IDS), [])

    def test_key_file_is_published_and_matches(self):
        key_file = catalog.ROOT / "site" / f"{indexnow.KEY}.txt"
        self.assertEqual(key_file.read_text(), indexnow.KEY)
        self.assertTrue(indexnow.KEY_LOCATION.startswith(SITE))

    def test_every_challenge_is_in_the_full_list(self):
        ids = {e["id"] for e in catalog.load()}
        urls = indexnow.all_urls(ids)
        for i in ids:
            self.assertIn(f"{SITE}c/{i}/", urls)


if __name__ == "__main__":
    unittest.main()
