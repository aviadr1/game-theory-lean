#!/usr/bin/env python3
"""Endless play in Coup, and the rules that remove it.

A state is (x, y, i, j, nx, ny, banned, last): the mover's and the other player's coins and cards, each one's remaining
budget of 'wasted' moves, whether the mover may not Steal (the other just stole from them), and the other's
last wasted move.  Moves, all at the mover's turn:
  gain 1, 2, 3        Income, Foreign Aid, Tax                       (needs x < 10)
  steal 1 or 2        Captain: take min(2, y) coins                   (needs x < 10, y >= 1)
  waste               a move that changes nothing: an Exchange, a blocked Foreign Aid or steal, or a
                      failed assassination (which also loses 3 coins) (needs x < 10)
  coup / assassinate  a kill for 7 or 3 coins; the victim loses a card (needs the coins; Coup forced at x >= 10)
The game ends when a player has no cards.  Without rules wasted moves are unlimited and steals can be answered by
steals; the state graph has cycles.  The rules (R1) at most NB wasted moves per player between card losses,
(R2) no Steal on the turn right after being stolen from, remove them.

    python3 coup_endless_play.py            # finds a cycle without rules, then the longest game with them
"""
import sys
from functools import lru_cache

sys.setrecursionlimit(1000000)
NB = 2
CAP = 10


def moves(s, rules):
    x, y, i, j, nx, ny, banned = s
    out = []
    if j == 0 or i == 0:
        return out
    if x < CAP:
        for g in (1, 2, 3):
            out.append((y, x + g, j, i, ny, nx, False))
        if y >= 1 and not (rules and banned):
            for t in {1, min(2, y)}:
                out.append((y - t, x + t, j, i, ny, nx, True))
        if not rules:
            out.append((y, x, j, i, ny, nx, False))                 # waste, unlimited
            if x >= 3:
                out.append((y, x - 3, j, i, ny, nx, False))         # failed assassination
        elif nx > 0:
            out.append((y, x, j, i, ny, nx - 1, False))
            if x >= 3:
                out.append((y, x - 3, j, i, ny, nx - 1, False))
        if x >= 3:
            out.append((y, x - 3, j - 1, i, NB if rules else 0, NB if rules else 0, False))
    if x >= 7:
        out.append((y, x - 7, j - 1, i, NB if rules else 0, NB if rules else 0, False))
    return out


def find_cycle(start, rules):
    color, path = {}, []
    def dfs(s):
        color[s] = 1; path.append(s)
        for t in moves(s, rules):
            if color.get(t) == 1:
                return path[path.index(t):] + [t]
            if t not in color:
                c = dfs(t)
                if c: return c
        color[s] = 2; path.pop()
        return None
    return dfs(start)


def longest(start, rules):
    @lru_cache(None)
    def L(s):
        ts = moves(s, rules)
        return 0 if not ts else 1 + max(L(t) for t in ts)
    return L(start)


if __name__ == "__main__":
    start = (2, 2, 2, 2, NB, NB, False)
    cyc = find_cycle(start, rules=False)
    print("no rules: cycle of length", len(cyc) - 1, "e.g.", cyc[:4])
    assert find_cycle(start, rules=True) is None
    print(f"with the rules (waste budget {NB}, no steal-back): no cycle; longest game from the start:",
          longest(start, rules=True), "plies")
    for nb in (0, 1, 2, 3):
        NB = nb
        print(f"  waste budget {nb}: longest game {longest((2, 2, 2, 2, nb, nb, False), True)} plies")
