#!/usr/bin/env python3
# /// script
# dependencies = ["pymupdf"]
# ///
"""Render a PDF so that the layout can be looked at, not guessed.

    uv run pages.py paper.pdf out/            # contact sheets and page statistics
    uv run pages.py paper.pdf out/ 3 7 12     # also full-size images of pages 3, 7 and 12

Contact sheets (six pages per image) show the texture of the paper: where the figures
are, which pages are unbroken text, whether displays and headings give the eye places
to land. Read the sheets first, then render single pages to check details.
Without uv: pip install pymupdf, then run with python3.
"""
import sys
from pathlib import Path

import pymupdf


def main():
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    pdf, out = Path(sys.argv[1]), Path(sys.argv[2])
    singles = [int(a) for a in sys.argv[3:]]
    out.mkdir(parents=True, exist_ok=True)
    doc = pymupdf.open(pdf)

    per_sheet, cols = 6, 3
    for start in range(0, len(doc), per_sheet):
        sheet = pymupdf.open()
        w, h = doc[0].rect.width, doc[0].rect.height
        rows = 2
        page = sheet.new_page(width=cols * w, height=rows * h)
        for k in range(start, min(start + per_sheet, len(doc))):
            col, row = (k - start) % cols, (k - start) // cols
            cell = pymupdf.Rect(col * w, row * h, (col + 1) * w, (row + 1) * h)
            page.show_pdf_page(cell, doc, k)
            page.draw_rect(cell, color=(0.8, 0.8, 0.8), width=1)
        name = out / f"sheet-{start + 1:02d}-{min(start + per_sheet, len(doc)):02d}.png"
        page.get_pixmap(dpi=62).save(name)
        print(name)

    print("\npage  words  displays+figures  note")
    for number, page in enumerate(doc, 1):
        words = len(page.get_text("words"))
        # A block that is clearly narrower than the text and centred is a display or figure.
        blocks = [b for b in page.get_text("blocks") if b[4].strip()]
        left = min((b[0] for b in blocks), default=0)
        right = max((b[2] for b in blocks), default=0)
        centred = sum(1 for b in blocks
                      if b[0] - left > 25 and right - b[2] > 25 and b[2] - b[0] > 30)
        centred += len(page.get_images()) + (1 if page.get_drawings() else 0)
        note = "wall of text" if words > 520 and centred < 2 else ""
        print(f"{number:>4}  {words:>5}  {centred:>16}  {note}")

    for number in singles:
        name = out / f"page-{number:02d}.png"
        doc[number - 1].get_pixmap(dpi=110).save(name)
        print(name)


if __name__ == "__main__":
    main()
