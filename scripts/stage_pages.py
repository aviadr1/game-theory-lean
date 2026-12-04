"""Prepare a Pages artifact whose HTML, scripts and styles use the same release."""
import argparse
from pathlib import Path
import re
import shutil
from urllib.parse import quote


# The site uses relative URLs in HTML attributes and static ES module imports.
LOCAL_ASSET = r"""(?:[\w.-]+/)*[\w.-]+\.(?:css|m?js)"""
HTML_ASSET = re.compile(rf"""\b(?:src|href)=(["'])({LOCAL_ASSET})\1""")
MODULE_IMPORT = re.compile(rf"""\b(?:from|import)\s*(["'])({LOCAL_ASSET})\1""")


def stage(source: Path, output: Path, revision: str) -> None:
    shutil.copytree(source, output)
    version = "?v=" + quote(revision, safe="")

    def versioned(match: re.Match) -> str:
        return match[0][:-1] + version + match[1]

    for path in output.rglob("*"):
        if path.suffix in {".html", ".js", ".mjs"}:
            pattern = HTML_ASSET if path.suffix == ".html" else MODULE_IMPORT
            path.write_text(pattern.sub(versioned, path.read_text()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("revision")
    args = parser.parse_args()
    stage(args.source, args.output, args.revision)
