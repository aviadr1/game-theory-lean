"""Exact solver for public-hand Coup (every claim is correctly challenged), and a check of ClockRace.lean.

Public-hand Coup (the 'every claim is checked' pole).  State: (mover coins, other coins, mover hand, other hand), hands sorted tuples of roles.
Roles: D Duke, A Assassin, C Contessa.  Moves: Income +1; Foreign Aid +2 (blocked if other holds D); Tax +3 (needs D; a bluff = lose a card, no effect);
Coup (7, other loses a card of its choice); Assassinate (3, needs A; other loses a card unless it holds C).  Forced coup at >=10.  Mover wins if other is eliminated.
Returns True if the mover wins.  Losing a card: the loser chooses which."""
import sys
from functools import lru_cache
sys.setrecursionlimit(100000)
CAP=10
def drop(h,i): return h[:i]+h[i+1:]
def losses(h): return {drop(h,i) for i in range(len(h))}
@lru_cache(None)
def win(c,o,h,g):
    """True iff the mover wins.  Blocked foreign aid and blocked assassinations are omitted (pointless, and they would allow stalling)."""
    if not g: return True
    if not h: return False
    res=[]
    forced = c>=CAP
    if not forced:
        res.append(not win(o,c+1,g,h))                       # income
        if 'D' not in g: res.append(not win(o,c+2,g,h))       # foreign aid, unblockable
        if 'D' in h: res.append(not win(o,c+3,g,h))           # tax
        else: res.append(any(not win(o,c,g,h2) for h2 in losses(h)))  # tax bluff: caught, lose a card
        if c>=3 and 'A' in h and 'C' not in g:
            res.append(all(not win(o,c-3,g2,h) for g2 in losses(g)))
    if c>=7:
        res.append(all(not win(o,c-7,g2,h) for g2 in losses(g)))
    return any(res)


def rate(mine, theirs):
    """Best coin income per turn: Tax 3 with a Duke, Foreign Aid 2 if the other has none, else Income 1."""
    return 3 if 'D' in mine else (1 if 'D' in theirs else 2)


def turns(c, j, r):
    return 0 if j == 0 else max(0, -(-(7 * j - c) // r)) + j


if __name__ == "__main__":
    import itertools
    roles = ['A', 'C', 'D']
    hands = [tuple(sorted(x)) for n in (1, 2) for x in itertools.combinations_with_replacement(roles, n)]
    for label, ok in (("hands without an Assassin (race formula, proved in ClockRace.lean)", lambda h: 'A' not in h),
                      ("hands with an Assassin (race formula is not the answer)", lambda h: 'A' in h)):
        bad = tot = 0
        for h in hands:
            for g in hands:
                if not (ok(h) and ok(g)) and label.startswith("hands without"):
                    continue
                if label.startswith("hands with ") and not ('A' in h or 'A' in g):
                    continue
                for c in range(11):
                    for o in range(11):
                        tot += 1
                        if win(c, o, h, g) != (turns(c, len(g), rate(h, g)) <= turns(o, len(h), rate(g, h))):
                            bad += 1
        print(f"{label}: {tot} states, {bad} disagree with the race formula")
