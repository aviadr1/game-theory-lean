#!/usr/bin/env python3
"""Draw the card art for catalog challenges (stdlib only).

    python3 scripts/challenge_art.py Nim/Bouton          # write catalog/Nim/Bouton.svg
    python3 scripts/challenge_art.py --all                # (re)draw every challenge with a scene
    python3 scripts/challenge_art.py --missing            # draw only challenges without art
    python3 scripts/challenge_art.py --sheet out.html     # contact sheet of all art, for review

Every challenge has a 200 × 200 SVG next to its TOML (`catalog/<Game>/<Name>.svg`).
The art follows the homepage's tabletop look (site/drip-base.css): warm card stock,
a wooden board, orange and blue pieces with a pressed underside, ink lines, and
Fredoka for the few numbers or labels. This file is a starter kit: add a scene for
your challenge to SCENES, or draw the SVG by hand following CONTRIBUTING.md.
"""

from __future__ import annotations

import argparse
import html
import math
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CATALOG = ROOT / "catalog"

# Colour roles from site/drip-base.css.
CARD = "#fffaf3"
GROUND = "#fff1e4"
WOOD = "#f6e4d1"
WOOD_EDGE = "#e2c4a4"
INK = "#34211a"
INK_SOFT = "#6e4f3e"
ORANGE = "#c9441b"
ORANGE_BRIGHT = "#ff7a45"
BLUE = "#2a8fd6"
FELT = "#1f5b4a"
GOLD = "#ffc83d"
SKY = "#cfeaff"
MINT = "#2eb872"
LINE_SOFT = "rgba(80,45,20,0.16)"
FONT = "Fredoka, 'DM Sans', system-ui, sans-serif"


def shade(color: str, k: float = 0.72) -> str:
    """A darker version of a hex colour, for the pressed underside of a piece."""
    c = color.lstrip("#")
    r, g, b = (int(c[i:i + 2], 16) for i in (0, 2, 4))
    return "#%02x%02x%02x" % (int(r * k), int(g * k), int(b * k))


# ------------------------------------------------------------------ primitives

def board(x, y, w, h, rx=16, fill=WOOD):
    """A wooden board with a visible edge underneath."""
    return (f'<rect x="{x}" y="{y + 5}" width="{w}" height="{h}" rx="{rx}" fill="{shade(fill, 0.86)}"/>'
            f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" fill="{fill}"/>')


def grid(x, y, cols, rows, cell, color=INK_SOFT, width=1.6, opacity=0.5):
    lines = []
    for i in range(cols + 1):
        lines.append(f'M{x + i * cell:.1f} {y}V{y + rows * cell:.1f}')
    for j in range(rows + 1):
        lines.append(f'M{x} {y + j * cell:.1f}H{x + cols * cell:.1f}')
    return (f'<path d="{" ".join(lines)}" stroke="{color}" stroke-width="{width}" '
            f'stroke-opacity="{opacity}" stroke-linecap="round" fill="none"/>')


def piece(cx, cy, r, fill, ring=None):
    """A round game piece: pressed underside, face, and a soft highlight."""
    d = max(2.0, r * 0.22)
    out = (f'<circle cx="{cx:.1f}" cy="{cy + d:.1f}" r="{r:.1f}" fill="{shade(fill)}"/>'
           f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{r:.1f}" fill="{fill}"/>')
    if ring:
        out += f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{r * 0.62:.1f}" fill="none" stroke="{ring}" stroke-width="{max(1.5, r * 0.16):.1f}"/>'
    if r >= 6:
        out += (f'<ellipse cx="{cx - r * 0.32:.1f}" cy="{cy - r * 0.38:.1f}" rx="{r * 0.34:.1f}" '
                f'ry="{r * 0.2:.1f}" fill="#fff" fill-opacity="0.35"/>')
    return out


def tile(x, y, w, h, fill, rx=10, rot=0, inner=""):
    """A card or tile with a pressed underside. `inner` is drawn in tile coordinates."""
    t = f' transform="rotate({rot} {x + w / 2:.1f} {y + h / 2:.1f})"' if rot else ""
    return (f'<g{t}><rect x="{x}" y="{y + 4}" width="{w}" height="{h}" rx="{rx}" fill="{shade(fill, 0.8)}"/>'
            f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" fill="{fill}"/>'
            f'<g transform="translate({x} {y})">{inner}</g></g>')


def text(x, y, s, size=20, fill=INK, weight=600, anchor="middle"):
    return (f'<text x="{x}" y="{y}" font-family="{FONT}" font-size="{size}" font-weight="{weight}" '
            f'fill="{fill}" text-anchor="{anchor}" dominant-baseline="central">{html.escape(s)}</text>')


def tag(x, y, s, fill=GOLD, color=INK, size=17):
    """A pill label, centred at (x, y)."""
    w = max(34, len(s) * size * 0.58 + 18)
    h = size + 12
    return (f'<rect x="{x - w / 2:.1f}" y="{y - h / 2 + 3:.1f}" width="{w:.1f}" height="{h}" rx="{h / 2}" fill="{shade(fill, 0.8)}"/>'
            f'<rect x="{x - w / 2:.1f}" y="{y - h / 2:.1f}" width="{w:.1f}" height="{h}" rx="{h / 2}" fill="{fill}"/>'
            + text(x, y + 1, s, size, color))


def path(d, stroke=INK, width=3, fill="none", dash=None, opacity=1):
    da = f' stroke-dasharray="{dash}"' if dash else ""
    return (f'<path d="{d}" stroke="{stroke}" stroke-width="{width}" fill="{fill}" stroke-linecap="round" '
            f'stroke-linejoin="round" stroke-opacity="{opacity}"{da}/>')


def arrow(x1, y1, x2, y2, color=INK, width=3.5, curve=0):
    """An arrow from (x1, y1) to (x2, y2), optionally bowed by `curve` pixels."""
    mx, my = (x1 + x2) / 2, (y1 + y2) / 2
    dx, dy = x2 - x1, y2 - y1
    n = math.hypot(dx, dy) or 1
    cx, cy = mx - dy / n * curve, my + dx / n * curve
    tx, ty = x2 - cx, y2 - cy
    tn = math.hypot(tx, ty) or 1
    ux, uy = tx / tn, ty / tn
    hx1, hy1 = x2 - ux * 9 - uy * 6, y2 - uy * 9 + ux * 6
    hx2, hy2 = x2 - ux * 9 + uy * 6, y2 - uy * 9 - ux * 6
    return (path(f"M{x1:.1f} {y1:.1f}Q{cx:.1f} {cy:.1f} {x2:.1f} {y2:.1f}", color, width)
            + path(f"M{hx1:.1f} {hy1:.1f}L{x2:.1f} {y2:.1f}L{hx2:.1f} {hy2:.1f}", color, width))


def check(x, y, s=1.0, color=MINT):
    return path(f"M{x - 9 * s:.1f} {y:.1f}l{6 * s:.1f} {6 * s:.1f}l{12 * s:.1f} -{13 * s:.1f}", color, 4.5 * s)


def cross(x, y, r, color=ORANGE, width=6):
    return path(f"M{x - r} {y - r}L{x + r} {y + r}M{x + r} {y - r}L{x - r} {y + r}", color, width)


def ring(x, y, r, color=BLUE, width=6):
    return f'<circle cx="{x}" cy="{y}" r="{r}" fill="none" stroke="{color}" stroke-width="{width}"/>'


def hexagon(cx, cy, r, fill, stroke=WOOD_EDGE):
    pts = " ".join(f"{cx + r * math.cos(math.radians(60 * i + 30)):.1f},{cy + r * math.sin(math.radians(60 * i + 30)):.1f}"
                   for i in range(6))
    return f'<polygon points="{pts}" fill="{fill}" stroke="{stroke}" stroke-width="2"/>'


def cube(cx, cy, s, top=None, left=None, right=None, n=3):
    """An isometric Rubik's cube. Faces are lists of n*n colours (row-major) or None for solved."""
    top = top or [GOLD] * (n * n)          # yellow-ish top
    left = left or [ORANGE] * (n * n)
    right = right or [BLUE] * (n * n)
    out = []
    a = math.radians(30)
    ex, ey = math.cos(a) * s, math.sin(a) * s  # isometric unit vectors

    def quad(p0, u, v, colors):
        for j in range(n):
            for i in range(n):
                k = 0.08
                pts = []
                for (di, dj) in ((i + k, j + k), (i + 1 - k, j + k), (i + 1 - k, j + 1 - k), (i + k, j + 1 - k)):
                    pts.append(f"{p0[0] + u[0] * di / n + v[0] * dj / n:.1f},{p0[1] + u[1] * di / n + v[1] * dj / n:.1f}")
                out.append(f'<polygon points="{" ".join(pts)}" fill="{colors[j * n + i]}" stroke="{INK}" '
                           f'stroke-width="1.2" stroke-linejoin="round"/>')

    top_c = (cx, cy - s)
    # silhouette with a pressed underside
    sil = (f"{cx:.1f},{cy - s:.1f} {cx + ex:.1f},{cy - s + ey:.1f} {cx + ex:.1f},{cy + ey:.1f} "
           f"{cx:.1f},{cy + s:.1f} {cx - ex:.1f},{cy + ey:.1f} {cx - ex:.1f},{cy - s + ey:.1f}")
    out.append(f'<polygon points="{sil}" fill="{INK}" transform="translate(0 5)" fill-opacity="0.25"/>')
    out.append(f'<polygon points="{sil}" fill="{INK}" stroke="{INK}" stroke-width="4" stroke-linejoin="round"/>')
    quad(top_c, (ex, ey), (-ex, ey), top)                           # top face
    quad((cx - ex, cy - s + ey), (ex, ey), (0, s), left)            # left face
    quad((cx, cy), (ex, -ey), (0, s), right)                        # right face
    return "".join(out)


def stones(x, y, count, color=ORANGE, r=8, per_row=4):
    """A heap of round stones, bottom-up from (x, y)."""
    out = []
    for k in range(count):
        row, col = divmod(k, per_row)
        out.append(piece(x + col * (2 * r + 3) + (row % 2) * (r + 1), y - row * (2 * r - 1), r, color))
    return "".join(out)


def heap(x, base, height, color=ORANGE, w=26):
    """A Nim heap: `height` stacked discs centred on x."""
    return "".join(f'<rect x="{x - w / 2}" y="{base - (i + 1) * 13 + 3}" width="{w}" height="11" rx="5.5" fill="{shade(color)}"/>'
                   f'<rect x="{x - w / 2}" y="{base - (i + 1) * 13}" width="{w}" height="11" rx="5.5" fill="{color}"/>'
                   for i in range(height))


def playing_card(x, y, label, rot=0, fill=CARD, color=INK, w=44, h=62, size=24):
    inner = (f'<rect x="3" y="3" width="{w - 6}" height="{h - 6}" rx="7" fill="none" stroke="{LINE_SOFT}" stroke-width="2"/>'
             + text(w / 2, h / 2 + 1, label, size, color))
    return tile(x, y, w, h, fill, 8, rot, inner)


def card_back(x, y, rot=0, fill=BLUE, w=44, h=62):
    inner = (f'<rect x="6" y="6" width="{w - 12}" height="{h - 12}" rx="6" fill="none" stroke="#fff" '
             f'stroke-opacity="0.55" stroke-width="2.5"/>'
             f'<path d="M{w / 2} 16l9 {h / 2 - 16}l-9 {h / 2 - 16}l-9 -{h / 2 - 16}z" fill="#fff" fill-opacity="0.35"/>')
    return tile(x, y, w, h, fill, 8, rot, inner)


def frame(body: str, title: str) -> str:
    return ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 200 200" width="200" height="200" '
            f'role="img" aria-label="{html.escape(title, quote=True)}">'
            f'<title>{html.escape(title)}</title>'
            f'<rect x="2" y="2" width="196" height="196" rx="28" fill="{CARD}"/>'
            f'<rect x="3" y="3" width="194" height="194" rx="27" fill="none" stroke="{LINE_SOFT}" stroke-width="2"/>'
            f'{body}</svg>\n')


# ------------------------------------------------------------------ shared scenes

def square_board(n, discs, x=34, y=34, size=132, piece_scale=0.36, felt=False):
    """An n×n board with discs: dict (col, row) -> colour."""
    cell = size / n
    out = [board(x - 8, y - 8, size + 16, size + 16, 16, FELT if felt else WOOD),
           grid(x, y, n, n, cell, "#d3e8de" if felt else INK_SOFT, 1.4 if n > 8 else 1.8, 0.55 if felt else 0.45)]
    for (c, r), col in discs.items():
        out.append(piece(x + (c + 0.5) * cell, y + (r + 0.5) * cell - 1, cell * piece_scale, col))
    return "".join(out)


def othello(n, label):
    m = n // 2
    discs = {(m - 1, m - 1): CARD, (m, m): CARD, (m - 1, m): INK, (m, m - 1): INK}
    if n >= 6:
        discs.update({(m + 1, m - 1): INK, (m - 2, m): CARD})
    return square_board(n, discs, felt=True, piece_scale=0.4) + tag(100, 176, label)


def tictactoe(cells, x=40, y=36, size=120, label=None, n=3, rows=None, highlight=None):
    rows = rows or n
    cell = size / n
    out = [board(x - 10, y - 10, n * cell + 20, rows * cell + 20, 18),
           path(" ".join([f"M{x + i * cell:.1f} {y + 6}V{y + rows * cell - 6:.1f}" for i in range(1, n)]
                         + [f"M{x + 6} {y + j * cell:.1f}H{x + n * cell - 6:.1f}" for j in range(1, rows)]),
                INK_SOFT, 3, opacity=0.7)]
    if highlight:
        out.append(path(highlight, GOLD, 12, opacity=0.9))
    for (c, r), mark in cells.items():
        cx, cy = x + (c + 0.5) * cell, y + (r + 0.5) * cell
        out.append(cross(cx, cy, cell * 0.24, ORANGE, max(4, cell * 0.12)) if mark == "X" else ring(cx, cy, cell * 0.25, BLUE, max(4, cell * 0.11)))
    if label:
        out.append(tag(100, 178, label))
    return "".join(out)


def connect_four(cols, rows, filled, label):
    cell = min(130 / cols, 112 / rows)
    w, h = cols * cell, rows * cell
    x, y = 100 - w / 2, 92 - h / 2
    out = [tile(x - 8, y - 8, w + 16, h + 16, BLUE, 14)]
    for c in range(cols):
        for r in range(rows):
            col = filled.get((c, r), shade(BLUE, 0.55))
            cx, cy = x + (c + 0.5) * cell, y + (r + 0.5) * cell
            if (c, r) in filled:
                out.append(piece(cx, cy, cell * 0.36, col))
            else:
                out.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{cell * 0.36:.1f}" fill="{CARD}"/>')
    out.append(tag(100, 176, label))
    return "".join(out)


def go_board(n, stones_at, label, x=36, y=30, size=124):
    cell = size / (n - 1)
    out = [board(x - 14, y - 14, size + 28, size + 28, 14),
           grid(x, y, n - 1, n - 1, cell, INK, 1.2 if n > 9 else 1.8, 0.55)]
    for (c, r), col in stones_at.items():
        out.append(piece(x + c * cell, y + r * cell, min(10, cell * 0.46), col))
    out.append(tag(100, 178, label))
    return "".join(out)


def cube_scene(label=None, top=None, left=None, right=None, n=3, extra=""):
    return cube(100, 86, 56, top, left, right, n) + extra + (tag(100, 176, label) if label else "")


def hex_board(n, cells, label, r=None):
    r = r or min(15, 70 / n)
    w = math.sqrt(3) * r
    out = []
    ox = 100 - (n - 1) * w * 0.75 - w / 2 + 4
    oy = 100 - (n - 1) * 1.5 * r / 2 - 6
    # coloured edges: orange top/bottom, blue left/right
    out.append(board(18, 22, 164, 140, 20))
    for j in range(n):
        for i in range(n):
            cx = ox + i * w + j * w / 2
            cy = oy + j * 1.5 * r
            out.append(hexagon(cx, cy, r, cells.get((i, j), CARD)))
    top_y = oy - r - 4
    bot_y = oy + (n - 1) * 1.5 * r + r + 4
    out.append(path(f"M{ox - w / 2:.1f} {top_y:.1f}H{ox + (n - 1) * w + w / 2:.1f}", ORANGE, 6))
    out.append(path(f"M{ox + (n - 1) * w / 2 - w / 2:.1f} {bot_y:.1f}H{ox + (n - 1) * w * 1.5 + w / 2:.1f}", ORANGE, 6))
    out.append(path(f"M{ox - w * 0.9:.1f} {oy:.1f}L{ox + (n - 1) * w / 2 - w * 0.9:.1f} {oy + (n - 1) * 1.5 * r:.1f}", BLUE, 6))
    out.append(path(f"M{ox + (n - 1) * w + w * 0.9:.1f} {oy:.1f}L{ox + (n - 1) * w * 1.5 + w * 0.9:.1f} {oy + (n - 1) * 1.5 * r:.1f}", BLUE, 6))
    out.append(tag(100, 178, label))
    return "".join(out)


def matrix_payoffs(rows, cols, values, label=None):
    """A small payoff table: values[r][c] are strings; positives orange, negatives blue."""
    cw, ch = 116 / cols, 96 / rows
    x0, y0 = 50, 40
    out = [board(x0 - 10, y0 - 10, 116 + 20, 96 + 20, 16)]
    for r in range(rows):
        for c in range(cols):
            v = values[r][c]
            fill = ORANGE if v.startswith("+") else BLUE if v.startswith("−") else CARD
            colr = "#fff" if fill != CARD else INK
            out.append(tile(x0 + c * cw + 3, y0 + r * ch + 3, cw - 6, ch - 8, fill, 9, 0,
                            text((cw - 6) / 2, (ch - 8) / 2, v, 18, colr)))
    if label:
        out.append(tag(100, 176, label))
    return "".join(out)


def bug(x, y, s=1.0, color=INK):
    """A cockroach glyph."""
    return (f'<g transform="translate({x} {y}) scale({s})">'
            f'<ellipse cx="0" cy="3" rx="9" ry="13" fill="{color}"/>'
            f'<circle cx="0" cy="-12" r="5" fill="{color}"/>'
            + path("M-8 -2l-9 -6M8 -2l9 -6M-9 5h-10M9 5h10M-8 12l-8 7M8 12l8 7M-3 -16l-5 -7M3 -16l5 -7", color, 2.4)
            + "</g>")


def skull(x, y, s=1.0, color=INK):
    return (f'<g transform="translate({x} {y}) scale({s})">'
            f'<path d="M-12 2a12 12 0 1 1 24 0v6h-5v5h-14v-5h-5z" fill="{color}"/>'
            f'<circle cx="-5" cy="0" r="3.5" fill="{CARD}"/><circle cx="5" cy="0" r="3.5" fill="{CARD}"/></g>')


def rose(x, y, s=1.0):
    return (f'<g transform="translate({x} {y}) scale({s})">'
            f'<circle r="11" fill="{ORANGE}"/>' + path("M-5 -2a5 5 0 1 1 6 6a8 8 0 1 1 -9 -9", "#fff", 2.2, opacity=0.8)
            + "</g>")


def gem(x, y, r, color):
    pts = f"{x},{y - r} {x + r},{y - r * 0.3} {x + r * 0.6},{y + r} {x - r * 0.6},{y + r} {x - r},{y - r * 0.3}"
    return (f'<polygon points="{pts}" fill="{shade(color)}" transform="translate(0 3)"/>'
            f'<polygon points="{pts}" fill="{color}"/>'
            f'<polygon points="{x},{y - r} {x + r * 0.45},{y - r * 0.3} {x - r * 0.45},{y - r * 0.3}" fill="#fff" fill-opacity="0.4"/>')


def meeple(x, y, s, color):
    d = ("M0 -18a6 6 0 1 1 0.1 0M-4 -12c-3 1 -14 3 -14 9c0 3 3 4 7 3l-6 14h9l4 -8l4 8h9l-6 -14"
         "c4 1 7 0 7 -3c0 -6 -11 -8 -14 -9z")
    return (f'<g transform="translate({x} {y}) scale({s})">'
            f'<path d="{d}" fill="{shade(color)}" transform="translate(0 2.5)"/><path d="{d}" fill="{color}"/></g>')


def chess_glyph(x, y, glyph, size=30, color=INK):
    return text(x, y, glyph, size, color, 400)


# ------------------------------------------------------------------ scenes, one per challenge

def cap_grid(points, n=3, x=52, y=40, size=96, label=None):
    cell = size / (n - 1)
    out = [board(x - 22, y - 22, size + 44, size + 44, 18)]
    for i in range(n):
        for j in range(n):
            on = (i, j) in points
            out.append(piece(x + i * cell, y + j * cell, 11 if on else 5, ORANGE if on else WOOD_EDGE))
    if label:
        out.append(tag(100, 178, label))
    return "".join(out)


def set_cards(label, count):
    """A fan of SET cards, one per dimension of F_3^n."""
    colors = [ORANGE, BLUE, MINT]
    out = []
    step = min(22, 110 / (count - 1))
    span = step * (count - 1)
    for k in range(count):
        rot = -6 * (count - 1) / 2 + 6 * k
        col = colors[k % 3]
        n = k % 3 + 1
        inner = (f'<rect x="3" y="3" width="34" height="54" rx="6" fill="none" stroke="{LINE_SOFT}" stroke-width="2"/>'
                 + "".join(f'<ellipse cx="20" cy="{30 + (d - (n - 1) / 2) * 13:.1f}" rx="10" ry="4.5" fill="{col}"/>'
                           for d in range(n)))
        out.append(tile(80 - span / 2 + k * step, 52 + abs(k - (count - 1) / 2) * 4, 40, 60, CARD, 7, rot, inner))
    out.append(tag(100, 168, label, size=18))
    return "".join(out)


def scene_capset(name):
    if name == "Dim2Exact":
        return cap_grid({(0, 0), (0, 1), (1, 0), (1, 1)}, label="cap = 4")
    if name == "Dim3Exact":
        out = []
        for k, (dx, dy) in enumerate(((28, 34), (78, 64), (128, 94))):
            out.append(board(dx - 12, dy - 12, 56, 56, 10))
            for i in range(3):
                for j in range(3):
                    on = (i + j + k) % 3 != 0 and (i * j + k) % 3 != 2
                    out.append(piece(dx + i * 16, dy + j * 16, 6 if on else 3, ORANGE if on else WOOD_EDGE))
        return "".join(out) + tag(60, 176, "cap = 9")
    if name == "AsymptoticBelowEG":
        out = [board(24, 26, 152, 120, 16), path("M40 130H164M40 130V40", INK_SOFT, 2.5),
               path("M44 52C70 60 100 100 160 120", BLUE, 4), path("M44 72C80 84 110 112 160 126", ORANGE, 4, dash="7 7")]
        return "".join(out) + tag(100, 174, "< 2.755ⁿ")
    labels = {"Dim4Exact": "F₃⁴ · 20", "Dim5Exact": "F₃⁵ · 45", "Dim6Exact": "F₃⁶ · 112", "Dim7UpperBound": "F₃⁷ ≤ 287"}
    return set_cards(labels[name], int(name[3]))


def scene_carcassonne(name):
    out = []
    for (cx, cy, kind) in ((36, 36, "road"), (100, 36, "city"), (36, 100, "field"), (100, 100, "road")):
        inner = ""
        if kind == "road":
            inner = path("M32 0V64", CARD, 9) + path("M32 0V64", INK_SOFT, 1.5, dash="5 6")
        elif kind == "city":
            inner = f'<path d="M0 0H64V22Q32 40 0 22z" fill="{ORANGE}" fill-opacity="0.85"/>'
        out.append(tile(cx, cy, 64, 64, MINT, 6, 0, inner))
    out.append(meeple(132, 64, 0.95, BLUE))
    out.append(meeple(70, 130, 0.95, ORANGE))
    return "".join(out) + tag(100, 182, "farms", size=15)


def scene_checkers(name):
    discs = {}
    for r in range(3):
        for c in range(8):
            if (r + c) % 2 == 1:
                discs[(c, r)] = ORANGE
    for r in range(5, 8):
        for c in range(8):
            if (r + c) % 2 == 1:
                discs[(c, r)] = BLUE
    out = [board(26, 26, 148, 148, 14)]
    cell = 132 / 8
    for r in range(8):
        for c in range(8):
            if (r + c) % 2 == 1:
                out.append(f'<rect x="{34 + c * cell:.1f}" y="{34 + r * cell:.1f}" width="{cell:.1f}" height="{cell:.1f}" fill="{WOOD_EDGE}"/>')
    for (c, r), col in discs.items():
        out.append(piece(34 + (c + 0.5) * cell, 34 + (r + 0.5) * cell - 1, cell * 0.36, col))
    return "".join(out) + tag(100, 100, "draw", size=18)


def scene_chess(name):
    n = 5
    out = [board(30, 22, 140, 140, 14)]
    cell = 124 / n
    for r in range(n):
        for c in range(n):
            if (r + c) % 2:
                out.append(f'<rect x="{38 + c * cell:.1f}" y="{30 + r * cell:.1f}" width="{cell:.1f}" height="{cell:.1f}" fill="{WOOD_EDGE}"/>')
    pos = {"KQKMateIn10": [(1, 3, "♔"), (2, 2, "♕"), (4, 0, "♚")],
           "KRKMateIn16": [(1, 3, "♔"), (3, 2, "♖"), (4, 0, "♚")],
           "Value": [(1, 4, "♔"), (3, 0, "♚"), (2, 2, "♘")]}[name]
    for c, r, g in pos:
        out.append(chess_glyph(38 + (c + 0.5) * cell, 30 + (r + 0.5) * cell + 1, g, 26))
    label = {"KQKMateIn10": "mate ≤ 10", "KRKMateIn16": "mate ≤ 16", "Value": "W · D · L ?"}[name]
    return "".join(out) + tag(100, 178, label)


def chomp(rows, cols, eaten=(), label=None, mark=None):
    cell = min(130 / cols, 100 / rows)
    x0 = 100 - cols * cell / 2
    y0 = 82 - rows * cell / 2
    out = []
    for r in range(rows):
        for c in range(cols):
            if (c, r) in eaten:
                continue
            fill = MINT if (c, r) == (0, rows - 1) else "#8a5a3c"
            if mark == (c, r):
                fill = GOLD
            out.append(tile(x0 + c * cell + 2, y0 + r * cell + 2, cell - 4, cell - 6, fill, 5))
    if label:
        out.append(tag(100, 172, label))
    return "".join(out)


def scene_chomp(name):
    if name == "FirstPlayerWins":
        return chomp(4, 6, {(5, 0), (4, 0), (5, 1)}, "first wins")
    if name == "ThreeByNUniqueOpening":
        return chomp(3, 7, {(6, 0), (5, 0)}, "3 × n", mark=(4, 0))
    return chomp(4, 6, set(), "top corner?", mark=(5, 0))


def scene_cockroach(name):
    if name == "SinglePass":
        return (card_back(44, 54, -10, FELT) + bug(66, 86, 0.95, "#fff") + tile(108, 40, 66, 46, CARD, 14, 0,
                text(33, 23, "bug?", 18)) + tag(100, 168, "½ bluff"))
    if name == "BluffRateUnique":
        return (piece(100, 84, 44, ORANGE) + f'<path d="M100 40a44 44 0 0 1 0 88z" fill="{BLUE}"/>'
                + text(78, 84, "½", 30, "#fff") + text(122, 84, "½", 30, "#fff") + tag(100, 168, "every eq."))
    out = [card_back(26, 56, -8, FELT), card_back(78, 50, 0, FELT), card_back(130, 56, 8, FELT),
           bug(48, 88, 0.7, "#fff"), arrow(66, 44, 96, 40, INK, 3, -10), arrow(118, 40, 148, 44, INK, 3, -10)]
    return "".join(out) + tag(100, 168, "cascade")


def scene_codenames(name):
    colors = [ORANGE, BLUE, CARD, BLUE, ORANGE, CARD, ORANGE, INK, BLUE, CARD, BLUE, ORANGE, CARD,
              ORANGE, BLUE, CARD, BLUE, CARD, ORANGE, BLUE, ORANGE, CARD, BLUE, ORANGE, CARD]
    out = [board(20, 18, 160, 136, 16)]
    for k, col in enumerate(colors):
        c, r = k % 5, k // 5
        out.append(tile(30 + c * 28, 28 + r * 24, 24, 18, col if k % 3 else CARD, 4))
    return "".join(out) + tag(100, 174, "9 vs 8")


def scene_connectfour(name):
    if name == "Board4x4Draw":
        return connect_four(4, 4, {(0, 3): ORANGE, (1, 3): BLUE, (1, 2): ORANGE, (2, 3): BLUE, (0, 2): BLUE}, "4 × 4 · draw")
    if name == "Board6x4SecondWins":
        return connect_four(6, 4, {(2, 3): ORANGE, (3, 3): BLUE, (3, 2): ORANGE, (2, 2): BLUE, (4, 3): ORANGE}, "6 × 4 · 2nd wins")
    return connect_four(7, 6, {(3, 5): ORANGE, (3, 4): BLUE, (3, 3): ORANGE, (2, 5): BLUE, (4, 5): ORANGE, (4, 4): BLUE}, "7 × 6 · 1st wins")


def crown(x, y, s=1.0, color=GOLD):
    return (f'<g transform="translate({x} {y}) scale({s})"><path d="M-16 8l-4 -20l12 10l8 -14l8 14l12 -10l-4 20z" '
            f'fill="{shade(color)}" transform="translate(0 3)"/><path d="M-16 8l-4 -20l12 10l8 -14l8 14l12 -10l-4 20z" fill="{color}"/></g>')


def scene_coup(name):
    if name == "ChallengeEquilibrium":
        return (card_back(52, 46, -8, FELT) + playing_card(100, 44, "?", 6, CARD, ORANGE, 48, 68, 34)
                + crown(76, 42, 0.8) + tag(100, 166, "challenge?"))
    if name == "HonestPlayIsExploitable":
        return (playing_card(74, 40, "Duke", 0, CARD, INK, 56, 78, 16) + crown(102, 58, 0.6)
                + cross(102, 104, 30, ORANGE, 7) + tag(100, 168, "never bluff?", size=16))
    return (card_back(78, 30, 0, FELT) + card_back(40, 92, -10, BLUE) + card_back(118, 92, 10, ORANGE)
            + path("M100 98L64 120M100 98L140 120", INK_SOFT, 2.5, dash="4 6") + tag(100, 176, "3 players"))


def bomb(x, y, s=1.0):
    return (f'<g transform="translate({x} {y}) scale({s})">' + piece(0, 0, 18, INK)
            + path("M10 -14q8 -10 16 -6", INK, 3) + f'<circle cx="27" cy="-8" r="4" fill="{GOLD}"/></g>')


def scene_explodingkittens(name):
    deck = "".join(tile(54 + k * 3, 52 - k * 3, 60, 84, ORANGE if k == 4 else shade(ORANGE, 0.9), 9) for k in range(5))
    if name == "DrawOnlyOdds":
        return deck + bomb(140, 110) + tag(100, 170, "odds?")
    return deck + bomb(84, 90, 0.9) + arrow(126, 66, 168, 66, BLUE, 4, -8) + tag(100, 170, "skip when?", size=16)


def scene_go(name):
    if name == "Go5x5":
        st = {(2, 2): INK, (1, 2): INK, (3, 1): CARD, (2, 1): CARD, (3, 3): INK, (1, 1): CARD}
        return go_board(5, st, "5 × 5 · B+25")
    st = {(3, 3): INK, (15, 3): CARD, (3, 15): CARD, (15, 15): INK, (9, 9): INK, (10, 9): CARD, (16, 5): INK}
    return go_board(19, st, "19 × 19 · ?")


def cup(x, y, s, color):
    d = "M-14 -16h28l-4 30h-20z"
    return (f'<g transform="translate({x} {y}) scale({s})"><path d="{d}" fill="{shade(color)}" transform="translate(0 3)"/>'
            f'<path d="{d}" fill="{color}"/><ellipse cx="-5" cy="-8" rx="3" ry="5" fill="#fff" fill-opacity="0.35"/>'
            f'<circle cx="-4" cy="-6" r="2" fill="{INK}"/><circle cx="4" cy="-6" r="2" fill="{INK}"/></g>')


def scene_gobblet(name):
    out = [board(30, 26, 140, 132, 18), grid(40, 36, 3, 3, 40, INK_SOFT, 2, 0.4)]
    if name == "FirstPlayerWins":
        out.append(path("M60 56L140 136", GOLD, 12, opacity=0.9))
        out += [cup(60, 56, 1.1, ORANGE), cup(100, 96, 1.35, ORANGE), cup(140, 136, 0.9, ORANGE), cup(140, 56, 1.0, BLUE),
                cup(60, 136, 0.8, BLUE)]
        return "".join(out) + tag(100, 178, "1st wins")
    out += [cup(100, 76, 1.35, ORANGE), cup(60, 116, 0.9, BLUE), cup(140, 116, 1.1, BLUE), cup(140, 56, 0.7, ORANGE)]
    return "".join(out) + tag(100, 176, "13 plies")


def scene_hanabi(name):
    cols = [ORANGE, BLUE, MINT, GOLD, CARD]
    out = []
    for k, col in enumerate(cols):
        out.append(playing_card(22 + k * 32, 54 + (k % 2) * 6, str(k + 1), 0, col, INK if col in (GOLD, CARD) else "#fff", 32, 50, 20))
    burst = "".join(path(f"M100 34L{100 + 18 * math.cos(math.radians(a)):.1f} {34 + 18 * math.sin(math.radians(a)):.1f}", GOLD, 3.5)
                    for a in range(0, 360, 45))
    return burst + "".join(out) + tag(100, 160, "≥ 24.8 / 25", size=16)


def scene_hex(name):
    if name == "Board3x3Win":
        return hex_board(3, {(1, 1): ORANGE}, "3 × 3 · 1st wins", r=18)
    if name == "NoDraws":
        cells = {(0, 0): ORANGE, (1, 0): BLUE, (0, 1): ORANGE, (1, 1): ORANGE, (2, 1): BLUE, (1, 2): ORANGE, (2, 2): BLUE,
                 (0, 2): BLUE, (2, 0): BLUE, (1, 3): ORANGE, (3, 3): BLUE, (0, 3): BLUE, (2, 3): BLUE, (3, 0): ORANGE,
                 (3, 1): BLUE, (3, 2): ORANGE}
        return hex_board(4, cells, "never a draw", r=14)
    return hex_board(5, {(2, 2): ORANGE, (1, 3): BLUE, (3, 1): ORANGE}, "n × n · 1st wins", r=11)


def scene_kinarow(name):
    k = int(name.replace("BreakerWins", ""))
    out = [board(14, 24, 172, 132, 16)]
    cell = 16
    out.append(f'<g opacity="0.55">{grid(18, 28, 10, 8, cell, INK_SOFT, 1.2, 0.6)}</g>')
    for i in range(min(k, 9)):
        out.append(piece(26 + i * cell + 8, 28 + 3.5 * cell, 6.5, ORANGE if i % 3 != 2 else ORANGE))
    out.append(piece(26 + 4 * cell + 8, 28 + 2.5 * cell, 6.5, BLUE))
    out.append(piece(26 + 6 * cell + 8, 28 + 4.5 * cell, 6.5, BLUE))
    out.append(tag(100, 176, f"{k} in a row · ℤ²"))
    return "".join(out)


def scene_kalah(name):
    out = [board(14, 46, 172, 92, 40)]
    for side, y in ((0, 72), (1, 112)):
        for i in range(6 if name == "Kalah64" else 4):
            n = 6 if name == "Kalah64" else 4
            x = 46 + i * (108 / (n - 1))
            out.append(f'<circle cx="{x:.1f}" cy="{y}" r="13" fill="{WOOD_EDGE}"/>')
            for s in range(4 if name == "Kalah64" else 2):
                out.append(piece(x - 4 + (s % 2) * 8, y - 3 + (s // 2) * 6, 3.6, [ORANGE, BLUE, MINT, GOLD][s]))
    out.append(f'<rect x="20" y="60" width="18" height="64" rx="9" fill="{WOOD_EDGE}"/>')
    out.append(f'<rect x="162" y="60" width="18" height="64" rx="9" fill="{WOOD_EDGE}"/>')
    return "".join(out) + tag(100, 172, "Kalah(6,4)" if name == "Kalah64" else "Kalah(m,n)")


def scene_kuhn(name, players=2):
    if players == 2:
        return (playing_card(40, 50, "J", -12) + playing_card(78, 44, "Q") + playing_card(116, 50, "K", 12)
                + tag(100, 160, "−1/18"))
    out = playing_card(26, 52, "J", -10) + playing_card(64, 46, "Q", -3) + playing_card(102, 46, "K", 3) + playing_card(140, 52, "A", 10)
    if name == "NonInterchangeableNash":
        out += arrow(60, 136, 140, 136, BLUE, 3.5, 12) + arrow(140, 136, 60, 136, ORANGE, 3.5, 12) + cross(100, 136, 9, INK, 4)
        return out + tag(100, 176, "can't mix equilibria", size=14)
    return out + tag(100, 160, "3 players", size=16)


def scene_leduc(name):
    return (playing_card(30, 60, "J", -8) + playing_card(64, 60, "Q", 0) + playing_card(98, 60, "K", 8)
            + playing_card(140, 36, "K", 0, GOLD) + tag(100, 164, "288 info sets", size=15))


def scene_mnk(name):
    if name == "Board2x2Win":
        return tictactoe({(0, 0): "X", (1, 0): "O", (0, 1): "X"}, 50, 40, 100, "2 × 2", n=2,
                         highlight="M75 62V112")
    if name == "Board4x3Win":
        return tictactoe({(1, 1): "X", (2, 1): "X", (2, 0): "O", (0, 2): "O"}, 30, 44, 140, "4 × 3", n=4, rows=3)
    if name == "CornerFork":
        return tictactoe({(0, 0): "X", (2, 2): "X", (1, 1): "O", (2, 0): "X", (1, 0): "O"}, label="fork",
                         highlight="M60 56H140M140 56V136")
    if name == "Gomoku":
        out = [board(18, 16, 164, 148, 16), grid(26, 24, 9, 8, 16, INK_SOFT, 1.3, 0.55)]
        for i in range(5):
            out.append(piece(42 + i * 16, 104 - i * 16, 6.5, INK))
        for (c, r) in ((2, 2), (6, 6), (7, 3), (4, 6)):
            out.append(piece(26 + c * 16, 24 + r * 16, 6.5, CARD))
        return "".join(out) + tag(100, 178, "15 × 15 · five")
    if name == "StrategyStealing":
        return (tictactoe({(1, 1): "X"}, 54, 34, 92) + arrow(150, 150, 50, 150, BLUE, 4, 14)
                + tag(100, 176, "no 2nd-player win", size=14))
    return tictactoe({(0, 0): "X", (1, 1): "O", (2, 2): "X", (2, 0): "O", (0, 2): "X", (0, 1): "O", (2, 1): "X", (1, 2): "O", (1, 0): "X"},
                     label="draw")


def scene_matrix(name):
    if name == "MatchingPenniesEquilibrium":
        return (piece(70, 80, 30, GOLD) + text(70, 80, "H", 24) + piece(130, 80, 30, shade(GOLD, 0.85)) + text(130, 80, "T", 24)
                + tag(100, 160, "½ · ½"))
    if name == "PenaltyKickEquilibrium":
        return (path("M36 126V54H164V126", INK, 5) + path("M36 54H164", INK, 5)
                + grid(40, 58, 8, 4, 15.5, INK_SOFT, 1, 0.35) + piece(100, 150, 11, CARD, INK)
                + arrow(100, 136, 62, 80, ORANGE, 4, 10) + arrow(100, 136, 142, 80, BLUE, 4, -10) + tag(100, 30, "2/3"))
    pts = [(100 + 52 * math.cos(math.radians(-90 + 72 * i)), 92 + 52 * math.sin(math.radians(-90 + 72 * i))) for i in range(5)]
    out = [path("M" + "L".join(f"{x:.1f} {y:.1f}" for x, y in pts) + "Z", INK_SOFT, 2.5, opacity=0.6),
           path("M" + "L".join(f"{pts[(2 * i) % 5][0]:.1f} {pts[(2 * i) % 5][1]:.1f}" for i in range(6)), INK_SOFT, 2.5, opacity=0.6)]
    for (x, y), col in zip(pts, (ORANGE, BLUE, MINT, GOLD, FELT)):
        out.append(piece(x, y, 15, col))
    return "".join(out) + tag(100, 172, "⅕ each")


def scene_nim(name):
    out = [board(20, 36, 160, 116, 16)]
    if name == "TwoEqualHeaps":
        out += [heap(72, 136, 5, ORANGE), heap(128, 136, 5, BLUE)]
        return "".join(out) + tag(100, 176, "[n, n]")
    out += [heap(56, 136, 3, ORANGE), heap(100, 136, 5, BLUE), heap(144, 136, 6, MINT)]
    return "".join(out) + tag(100, 176, "3 ⊕ 5 ⊕ 6 = 0")


def scene_othello(name):
    return othello(int(name.replace("Othello", "")),
                   {"Othello4": "4 × 4 · 2nd wins", "Othello6": "6 × 6 · 2nd wins", "Othello8": "8 × 8 · draw"}[name])


def rps_glyph(x, y, kind, color):
    out = piece(x, y, 24, color)
    if kind == "rock":
        out += f'<circle cx="{x}" cy="{y}" r="9" fill="#fff" fill-opacity="0.85"/>'
    elif kind == "paper":
        out += f'<rect x="{x - 8}" y="{y - 11}" width="16" height="22" rx="2" fill="#fff" fill-opacity="0.9"/>'
    else:
        out += path(f"M{x - 9} {y - 9}L{x + 9} {y + 9}M{x + 9} {y - 9}L{x - 9} {y + 9}", "#fff", 4)
    return out


def scene_rps(name):
    out = [rps_glyph(100, 50, "rock", ORANGE), rps_glyph(54, 124, "paper", BLUE), rps_glyph(146, 124, "scissors", MINT),
           arrow(82, 66, 66, 98, INK_SOFT, 3, 6), arrow(78, 130, 120, 130, INK_SOFT, 3, -6), arrow(134, 98, 118, 68, INK_SOFT, 3, 6)]
    return "".join(out) + tag(100, 178, "⅓ each" if name == "UniformEquilibrium" else "only ⅓ · ⅓ · ⅓", size=15 if name != "UniformEquilibrium" else 17)


def scene_rubik(name):
    W = "#ffffff"
    solved_top = [W] * 9
    if name == "SingleEdgeFlip":
        top = solved_top[:]; top[7] = ORANGE
        left = [ORANGE] * 9; left[1] = W
        return cube_scene("one edge flipped", top, left)
    if name == "SingleCornerTwist":
        top = solved_top[:]; top[6] = BLUE
        left = [ORANGE] * 9; left[0] = W
        right = [BLUE] * 9; right[0] = ORANGE
        return cube_scene("one corner twisted", top, left, right)
    if name == "TwoEdgeSwap":
        left = [ORANGE] * 9; left[1] = BLUE
        right = [BLUE] * 9; right[1] = ORANGE
        return cube_scene("two edges swapped", solved_top, left, right)
    if name == "PocketGodsNumber":
        return cube_scene("2×2×2 · 11", [W, GOLD, W, W], [ORANGE, BLUE, ORANGE, ORANGE], [BLUE, BLUE, MINT, BLUE], n=2)
    if name == "SuperflipTwenty":
        top = [W, ORANGE, W, BLUE, W, BLUE, W, ORANGE, W]
        left = [ORANGE, W, ORANGE, BLUE, ORANGE, MINT, ORANGE, GOLD, ORANGE]
        right = [BLUE, W, BLUE, ORANGE, BLUE, MINT, BLUE, GOLD, BLUE]
        return cube_scene("superflip · 20", top, left, right)
    if name == "PreserveCrossEdge":
        top = [GOLD, MINT, BLUE, W, W, ORANGE, MINT, W, GOLD]
        return cube_scene("keep the cross edge", top, [BLUE, ORANGE, GOLD, ORANGE, ORANGE, ORANGE, MINT, ORANGE, BLUE],
                          [GOLD, BLUE, ORANGE, BLUE, BLUE, MINT, ORANGE, BLUE, MINT])
    top = [GOLD, W, BLUE, ORANGE, W, MINT, W, BLUE, ORANGE]
    left = [MINT, ORANGE, W, BLUE, ORANGE, GOLD, ORANGE, W, BLUE]
    right = [ORANGE, GOLD, BLUE, W, BLUE, ORANGE, MINT, BLUE, W]
    return cube_scene("God's number · 20", top, left, right)


def scene_saboteur(name):
    out = []
    for k in range(4):
        inner = path("M0 30H40", CARD, 10)
        if k == 2:
            inner = path("M0 30H14M26 30H40", CARD, 10) + path("M14 22L26 38", ORANGE, 4)
        out.append(tile(14 + k * 44, 58, 40, 60, "#8a5a3c", 6, 0, inner))
    pick = path("M150 32l-20 26", INK, 5) + path("M134 28q16 -6 26 10", INK, 5)
    return "".join(out) + pick + tag(100, 160, "who's the saboteur?", size=14)


def scene_secrethitler(name):
    ja = tile(40, 40, 54, 76, MINT, 10, -6, text(27, 38, "Ja!", 18, "#fff"))
    nein = tile(106, 40, 54, 76, ORANGE, 10, 6, text(27, 38, "Nein", 16, "#fff"))
    return ja + nein + tile(70, 122, 60, 36, GOLD, 10, 0, check(30, 18, 1.0, INK)) + tag(100, 178, "certificate", size=15)


def scene_skull(name):
    out = []
    for k, (x, y) in enumerate(((60, 66), (100, 56), (140, 66))):
        for d in range(3):
            out.append(piece(x, y + 22 - d * 7, 22, [FELT, BLUE, ORANGE][k]))
    out.append(piece(80, 128, 22, CARD) + rose(80, 128, 1.1))
    out.append(piece(124, 128, 22, CARD) + skull(124, 127, 0.95))
    return "".join(out) + tag(100, 176, "own stack first", size=15)


def scene_splendor(name):
    out = [gem(52, 62, 16, ORANGE), gem(92, 54, 16, BLUE), gem(132, 62, 16, MINT), gem(72, 104, 16, INK), gem(112, 104, 16, CARD)]
    out.append(tile(140, 92, 40, 54, GOLD, 8, 8, text(20, 27, "15", 20)))
    return "".join(out) + tag(84, 166, "fastest race", size=15)


def scene_sprague(name):
    out = [path("M58 40L36 84M58 40L80 84M36 84L24 128M36 84L48 128", INK_SOFT, 3)]
    for (x, y) in ((58, 40), (36, 84), (80, 84), (24, 128), (48, 128)):
        out.append(piece(x, y, 8, BLUE))
    out.append(text(108, 86, "≡", 34, INK))
    out.append(heap(152, 130, 4, ORANGE, 30))
    return "".join(out) + tag(100, 170, "*n")


def scene_sprouts(name):
    if name == "Sprouts63":
        out = [board(20, 20, 160, 130, 18)]
        for k in range(63):
            r, c = divmod(k, 9)
            out.append(piece(36 + c * 16 + (r % 2) * 6, 36 + r * 15, 4, INK))
        out.append(path("M36 36C60 20 80 60 52 66", ORANGE, 3) + path("M118 81C140 70 150 100 130 111", BLUE, 3))
        return "".join(out) + tag(100, 174, "n = 63")
    pts = [(56, 60), (144, 60), (100, 132), (60, 118)]
    out = [path("M56 60C80 30 120 30 144 60", BLUE, 3.5), path("M144 60C160 100 130 130 100 132", ORANGE, 3.5),
           path("M56 60C40 80 44 104 60 118", BLUE, 3.5), path("M100 82C120 82 120 104 100 104C86 104 84 90 100 82", ORANGE, 3.5)]
    for (x, y) in pts + [(100, 32), (100, 82)]:
        out.append(piece(x, y, 6, INK))
    return "".join(out) + tag(100, 172, "n mod 6 ∈ {3,4,5}", size=15)


def scene_subtraction(name):
    out = [board(16, 58, 168, 70, 16)]
    n = 8 if name == "Mod4" else 10
    for i in range(n):
        out.append(piece(32 + i * 15.5, 93, 7, ORANGE if i >= n - 3 else BLUE))
    out.append(path(f"M{32 + (n - 3) * 15.5 - 9:.1f} 76H{32 + (n - 1) * 15.5 + 9:.1f}", INK, 2.5, dash="3 5"))
    label = "n ≡ 0 (mod 4)" if name == "Mod4" else "(m+1) ∣ n"
    return "".join(out) + tag(100, 34, "take 1–3" if name == "Mod4" else "take 1–m", BLUE, "#fff", 15) + tag(100, 166, label)


def scene_sylver(name):
    vals = {"HutchingsTheorem": ["5", "7", "11"], "NoCompositeWinningOpening": ["4", "6", "9"], "Opening16": ["16"]}[name]
    out = []
    if len(vals) == 1:
        out.append(piece(100, 84, 44, GOLD) + text(100, 84, "16", 38))
        label = "$1,000 question"
    else:
        for i, v in enumerate(vals):
            out.append(piece(56 + i * 44, 84, 22, GOLD) + text(56 + i * 44, 84, v, 22))
        label = "primes ≥ 5 win" if name == "HutchingsTheorem" else "composites lose?"
    return "".join(out) + tag(100, 164, label, size=15)


def scene_taki(name):
    cols = [ORANGE, BLUE, MINT, GOLD]
    out = [playing_card(34 + k * 30, 46 + abs(k - 1.5) * 6, s, -18 + k * 12, c, "#fff" if c != GOLD else INK, 46, 66, 20)
           for k, (c, s) in enumerate(zip(cols, ["7", "+2", "⇄", "★"]))]
    return "".join(out) + tag(100, 164, "open hands")


def scene_tickettoride(name):
    cities = {"A": (40, 52), "B": (100, 40), "C": (160, 62), "D": (70, 120), "E": (138, 128)}
    out = [board(16, 22, 168, 134, 16)]
    for a, b, col in (("A", "B", ORANGE), ("B", "C", BLUE), ("A", "D", MINT), ("D", "E", ORANGE), ("B", "E", GOLD), ("C", "E", BLUE)):
        (x1, y1), (x2, y2) = cities[a], cities[b]
        out.append(path(f"M{x1} {y1}L{x2} {y2}", shade(col), 9) + path(f"M{x1} {y1}L{x2} {y2}", col, 7, dash="12 4"))
    for x, y in cities.values():
        out.append(piece(x, y, 7, CARD, INK))
    out.append(cross(119, 84, 9, INK, 4))
    return "".join(out) + tag(100, 176, "min cut")


def scene_uno(name):
    cols = [ORANGE, BLUE, MINT, GOLD]
    if name == "SinglePlayerNPComplete":
        out = [playing_card(24 + k * 14, 50 + abs(k - 4) * 3, s, -20 + k * 5, cols[k % 4], "#fff" if k % 4 != 3 else INK, 40, 58, 18)
               for k, s in enumerate("372955813")]
        return "".join(out) + tag(100, 164, "NP-hard")
    out = [playing_card(30 + k * 30, 46, s, -15 + k * 10, c, "#fff" if c != GOLD else INK, 46, 66, 22)
           for k, (c, s) in enumerate(zip(cols, ["3", "3", "5", "5"]))]
    return "".join(out) + tag(100, 164, "play it out")


def scene_unicorns(name):
    if name == "DeadlockFreedom":
        stack = "".join(tile(62, 96 - k * 18, 76, 34, [ORANGE, BLUE, GOLD][k], 9) for k in range(3))
        return (stack + arrow(52, 140, 148, 140, BLUE, 4, 18)
                + arrow(140, 44, 60, 44, ORANGE, 4, 26) + tag(100, 176, "always resolves", size=15))
    out = []
    for k in range(5):
        col = ORANGE if k % 2 == 0 else BLUE
        if name == "SuperNeighWar" and k == 4:
            col = GOLD
        label = ("Super Neigh" if col == GOLD else "Neigh") if k == 4 else ""
        out.append(tile(46 + k * 6, 118 - k * 20, 108, 40, col, 10, 0,
                        text(54, 20, label, 15, INK if col == GOLD else "#fff") if label else ""))
    return "".join(out) + tag(100, 180, "b ≤ a" if name == "NeighWar" else "super ends it", size=15)


def scene_werewolf(name):
    out = [playing_card(28, 60, "?", -6, FELT, "#fff"), playing_card(78, 54, "?", 0, FELT, "#fff"), playing_card(128, 60, "?", 6, FELT, "#fff"),
           f'<path d="M100 22a16 16 0 1 0 14 22a12 12 0 1 1 -14 -22z" fill="{GOLD}"/>',
           arrow(56, 136, 100, 136, ORANGE, 3.5, 10), arrow(100, 136, 144, 136, BLUE, 3.5, 10)]
    return "".join(out) + tag(100, 176, "who is who?", size=15)


def scene_wythoff(name):
    out = [board(24, 22, 152, 140, 16), grid(34, 32, 7, 6, 18, INK_SOFT, 1.4, 0.45)]
    if name == "Cold12":
        out.append(piece(34 + 1 * 18, 32 + 4 * 18, 8, GOLD) + piece(34 + 2 * 18, 32 + 5 * 18, 6, WOOD_EDGE))
        out.append(chess_glyph(34 + 5 * 18, 32 + 1 * 18, "♛", 26))
        out.append(path(f"M{34 + 5 * 18} {32 + 18}L{34 + 1 * 18 + 6} {32 + 5 * 18 - 6}", ORANGE, 2.5, dash="4 5"))
        return "".join(out) + tag(100, 178, "(1, 2) is cold")
    phi = (1 + 5 ** 0.5) / 2
    for k in range(1, 4):
        a, b = int(k * phi), int(k * phi * phi)
        if b <= 6:
            out.append(piece(34 + a * 18, 32 + (6 - b) * 18, 6, ORANGE))
            out.append(piece(34 + b * 18, 32 + (6 - a) * 18, 6, BLUE))
    out.append(path("M34 140L160 62", GOLD, 3, dash="6 6"))
    return "".join(out) + tag(100, 178, "⌊kφ⌋, ⌊kφ²⌋", size=16)


SCENES = {
    "CapSet": scene_capset, "Carcassonne": scene_carcassonne, "Checkers": scene_checkers, "Chess": scene_chess,
    "Chomp": scene_chomp, "CockroachPoker": scene_cockroach, "Codenames": scene_codenames,
    "ConnectFour": scene_connectfour, "Coup": scene_coup, "ExplodingKittens": scene_explodingkittens,
    "Go": scene_go, "GobbletGobblers": scene_gobblet, "Hanabi": scene_hanabi, "Hex": scene_hex,
    "KInARow": scene_kinarow, "Kalah": scene_kalah, "KuhnPoker": lambda n: scene_kuhn(n, 2),
    "KuhnPoker3": lambda n: scene_kuhn(n, 3), "LeducPoker": scene_leduc, "MNK": scene_mnk,
    "MatrixClassics": scene_matrix, "Nim": scene_nim, "Othello": scene_othello,
    "RockPaperScissors": scene_rps, "RubiksCube": scene_rubik, "Saboteur": scene_saboteur,
    "SecretHitler": scene_secrethitler, "Skull": scene_skull, "Splendor": scene_splendor,
    "SpragueGrundy": scene_sprague, "Sprouts": scene_sprouts, "SubtractionGame": scene_subtraction,
    "SylverCoinage": scene_sylver, "Taki": scene_taki, "TicketToRide": scene_tickettoride, "Uno": scene_uno,
    "UnstableUnicorns": scene_unicorns, "Werewolf": scene_werewolf, "Wythoff": scene_wythoff,
}


def fallback(game: str, name: str) -> str:
    """A placeholder for a game without a scene: replace it with real art."""
    initials = "".join(ch for ch in game if ch.isupper())[:3] or game[:3]
    return board(40, 40, 120, 100, 20) + text(100, 90, initials, 40) + tag(100, 168, name[:14], size=15)


def draw(pid: str) -> str:
    game, name = pid.split("/")
    with (CATALOG / f"{pid}.toml").open("rb") as f:
        title = tomllib.load(f)["title"]
    scene = SCENES.get(game)
    return frame(scene(name) if scene else fallback(game, name), title)


def all_ids() -> list[str]:
    return [p.relative_to(CATALOG).with_suffix("").as_posix() for p in sorted(CATALOG.rglob("*.toml"))]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("ids", nargs="*", help="challenge ids such as Nim/Bouton")
    ap.add_argument("--all", action="store_true", help="draw every challenge")
    ap.add_argument("--missing", action="store_true", help="draw challenges that have no SVG yet")
    ap.add_argument("--sheet", metavar="HTML", help="write a contact sheet of all challenge art")
    args = ap.parse_args()
    ids = all_ids() if args.all else [i for i in all_ids() if not (CATALOG / f"{i}.svg").exists()] if args.missing else args.ids
    for pid in ids:
        (CATALOG / f"{pid}.svg").write_text(draw(pid), encoding="utf-8", newline="\n")
        print(f"wrote catalog/{pid}.svg")
    if args.sheet:
        cells = "".join(f'<figure><img src="{(CATALOG / (i + ".svg")).as_uri()}" width="200" height="200">'
                        f"<figcaption>{html.escape(i)}</figcaption></figure>" for i in all_ids())
        Path(args.sheet).write_text(
            "<!doctype html><meta charset=utf-8><style>body{margin:16px;background:#fff1e4;font:12px system-ui;"
            "display:grid;grid-template-columns:repeat(8,200px);gap:14px}figure{margin:0}figcaption{color:#6e4f3e}</style>"
            + cells, encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
