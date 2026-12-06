#!/usr/bin/env python3
"""Exact solver for public-card Coup with all five roles, and tests of the race laws.

Roles: D Duke, A Assassin, C Contessa, K Captain, E Ambassador.  Every card is public, so every claim
is correctly challenged: bluffs are never useful and are left out, and so are blocked actions.
Moves: Income +1; Foreign Aid +2 if the other has no Duke; Tax +3 with a Duke; Steal (Captain) takes
min(2, other's coins) if the other has neither Captain nor Ambassador; Assassinate (3 coins, Assassin)
if the other has no Contessa; Coup (7).  A player with 10 or more coins must Coup.  The Ambassador's
exchange changes nothing when cards are public, so its only value here is blocking steals.
Anti-repetition: a player cannot Steal on the turn right after being stolen from.
Returns True iff the mover wins.
"""
import sys
from functools import lru_cache
sys.setrecursionlimit(1000000)
CAP = 10


def losses(h):
    return {h[:i] + h[i + 1:] for i in range(len(h))}


@lru_cache(None)
def win(c, o, h, g, banned=False):
    """Mover has c coins and hand h; other has o and g.  `banned`: mover may not Steal."""
    if not g:
        return True
    if not h:
        return False
    res = []
    if c < CAP:
        res.append(not win(o, c + 1, g, h))
        if 'D' not in g:
            res.append(not win(o, c + 2, g, h))
        if 'D' in h:
            res.append(not win(o, c + 3, g, h))
        if 'K' in h and not banned and o > 0 and 'K' not in g and 'E' not in g:
            t = min(2, o)
            res.append(not win(o - t, c + t, g, h, True))
        if c >= 3 and 'A' in h and 'C' not in g:
            res.append(all(not win(o, c - 3, g2, h) for g2 in losses(g)))
    if c >= 7:
        res.append(all(not win(o, c - 7, g2, h) for g2 in losses(g)))
    return any(res)


def race(c, o, h, g, r, s):
    j, i = len(g), len(h)
    T = lambda x, k, q: 0 if k == 0 else max(0, -(-(7 * k - x) // q)) + k
    return T(c, j, r) <= T(o, i, s)


def rate(mine, theirs):
    return 3 if 'D' in mine else (1 if 'D' in theirs else 2)


if __name__ == "__main__":
    import itertools
    from collections import defaultdict
    roles = "ACDEK"
    hands = [tuple(sorted(x)) for n in (1, 2) for x in itertools.combinations_with_replacement(roles, n)]
    stats = defaultdict(lambda: [0, 0])
    for h in hands:
        for g in hands:
            kind = ''.join(sorted({r for r in 'AK' if r in h or r in g})) or 'none'
            for c in range(11):
                for o in range(11):
                    stats[kind][0] += 1
                    stats[kind][1] += win(c, o, h, g) != race(c, o, h, g, rate(h, g), rate(g, h))
    print("states where the exact winner differs from the Duke/Foreign-Aid/Income race law")
    for k, (n, b) in sorted(stats.items()):
        print(f"  Assassin/Captain present in either hand = {k:>4}: {b:5d} of {n:5d} ({100 * b / n:.1f}%)")
