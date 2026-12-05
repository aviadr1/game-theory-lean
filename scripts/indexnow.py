"""Tell IndexNow search engines which pages a deploy changed.

    python3 scripts/indexnow.py --since <sha>   # pages changed since that commit (the push's `before`)
    python3 scripts/indexnow.py --all           # every page, e.g. the first time
    python3 scripts/indexnow.py --dry-run ...   # print the URLs, send nothing

IndexNow (https://www.indexnow.org) is read by Bing, Yandex, Seznam and Naver, and Bing's index
feeds ChatGPT search and DuckDuckGo. Google does not use it: Google reads sitemap.xml, submitted
once in Search Console. The key is public by design; site/<key>.txt proves we may submit URLs
under the site's path.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import catalog  # noqa: E402

KEY = "72ac82877a095c278c4179b775314b30"
SITE_URL = catalog.SITE.rstrip("/") + "/"
HOST = SITE_URL.split("/")[2]
KEY_LOCATION = f"{SITE_URL}{KEY}.txt"
ENDPOINT = "https://api.indexnow.org/indexnow"
# Pages that list or summarize every challenge, so any challenge change touches them too.
SUMMARIES = ["", "c/", "llms.txt", "llms-full.txt"]


def all_urls(ids: set[str]) -> list[str]:
    return [SITE_URL + u for u in SUMMARIES + ["games.html", "guides/"] + [f"c/{i}/" for i in sorted(ids)]]


def urls_for_paths(paths: list[str], ids: set[str]) -> list[str]:
    """The published pages that a set of changed repository paths affects."""
    pages: list[str] = []
    for path in paths:
        top, _, rest = path.partition("/")
        stem = rest.rsplit(".", 1)[0]
        if top in ("catalog", "Problems", "Solutions") and stem in ids:
            pages += SUMMARIES + [f"c/{stem}/"]
        elif top == "site" or path.startswith("scripts/"):
            pages += SUMMARIES + ["games.html"]
        elif top == "docs" or (top == "Games" and path.endswith(".md")):
            pages.append("guides/")
    return [SITE_URL + p for p in dict.fromkeys(pages)]


def changed_paths(since: str) -> list[str] | None:
    try:
        out = subprocess.run(["git", "diff", "--name-only", since, "HEAD"], cwd=catalog.ROOT,
                             capture_output=True, text=True, check=True).stdout
    except (OSError, subprocess.CalledProcessError):
        return None
    return out.split()


def submit(urls: list[str]) -> int:
    body = json.dumps({"host": HOST, "key": KEY, "keyLocation": KEY_LOCATION, "urlList": urls}).encode()
    request = urllib.request.Request(ENDPOINT, data=body, method="POST",
                                     headers={"Content-Type": "application/json; charset=utf-8"})
    try:
        with urllib.request.urlopen(request, timeout=30) as response:
            status = response.status
    except urllib.error.HTTPError as error:
        status = error.code
    meaning = {200: "accepted", 202: "received; the key is being validated", 400: "bad request",
               403: "key not valid (is the key file live?)", 422: "URLs do not match the host or key location",
               429: "too many requests"}.get(status, "unexpected response")
    print(f"IndexNow: {len(urls)} URLs → HTTP {status} ({meaning})")
    return 0 if status in (200, 202) else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--since", help="commit the deployed site was built from last time")
    ap.add_argument("--all", action="store_true", help="submit every page")
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()
    ids = {e["id"] for e in catalog.load()}
    paths = None if args.all or not args.since or set(args.since) == {"0"} else changed_paths(args.since)
    urls = all_urls(ids) if paths is None else urls_for_paths(paths, ids)
    if not urls:
        print("IndexNow: no published page changed")
        return 0
    if args.dry_run:
        print("\n".join(urls))
        return 0
    return submit(urls)


if __name__ == "__main__":
    sys.exit(main())
