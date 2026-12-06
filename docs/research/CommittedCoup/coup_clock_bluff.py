#!/usr/bin/env python3
"""Bluff stakes from the clock, and cognitive load on the observers.

coup_bluff_calc.py takes the stakes K (what a Tax that stands is worth to the claimant, in cards) as an
input.  The clock fixes it.  In ClockRace.lean a player's turns to win are
    turns(r, c, j) = ceil((7 j - c) / r) + j,
a card lost by the claimant saves the other player kappa = turns(s, o, i) - turns(s, o, i-1) turns, and
a Tax over an Income saves the claimant Delta = turns(r, c + 1, j) - turns(r, c + 3, j) turns, which is
1 or 0 (tax_quantum).  So K = Delta / kappa, in cards, and L = 1.

Cognitive load on the observers lowers readability rho: they see the true nervous rate with probability rho
and a fair coin otherwise (bluffer rates and the true rate both move to rho * rate + (1 - rho) / 2).

    python3 coup_clock_bluff.py                 # stakes by coin count, then load
"""
import argparse
from fractions import Fraction as F

import coup_bluff_calc as cc


def turns(r, c, j):
    return 0 if j == 0 else max(0, -(-(7 * j - c) // r)) + j


def stakes(c, o, i, j, r=3, s=3):
    """(Delta, kappa, K) for a Tax claim by a player with c coins and i cards against j cards and o coins."""
    delta = turns(r, c + 1, j) - turns(r, c + 3, j)
    kappa = turns(s, o, i) - turns(s, o, i - 1)
    return delta, kappa, F(delta, kappa)


def read(scripts, a, rho, q=F(1, 2)):
    shift = lambda x: rho * x + (1 - rho) * q
    return [(w, shift(b)) for w, b in scripts], shift(a)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--opponent-coins", type=int, default=2)
    ap.add_argument("--true-rate", default="3/8")
    ap.add_argument("--bluff-scripts", default="3/10:1/2,9/10:1/2")
    ap.add_argument("--readability", default="1")
    ap.add_argument("--cards", type=int, default=15)
    ap.add_argument("--duke", type=int, default=3)
    a = ap.parse_args()
    scripts, tr = cc.parse_scripts(a.bluff_scripts), F(a.true_rate)
    print("stakes from the clock (two cards each, both with a Duke), by the claimant's coin count")
    shown = {}
    for c in range(0, 10):
        d, k, K = stakes(c, a.opponent_coins, 2, 2)
        sc, tt = read(scripts, tr, F(a.readability))
        r = cc.solve(a.cards, a.duke, 2, cc.TellModel(sc, tt, 2), K, F(1), K) if K > 0 else None
        shown[c] = (K, r)
        print(f"  c={c}: Tax saves {d} turn(s), a card is worth {k} turns, K={K}; " +
              (f"break-even bluff frequency {r['beta']:.3f}" if r else "bluffing a Tax gains nothing"))
    print("cognitive load on the observers at the first coin count with K > 0")
    c0 = next(c for c, (K, r) in shown.items() if K > 0)
    K = shown[c0][0]
    for rho in (F(1), F(3, 4), F(1, 2), F(1, 4), F(0)):
        sc, tt = read(scripts, tr, rho)
        r = cc.solve(a.cards, a.duke, 2, cc.TellModel(sc, tt, 2), K, F(1), K)
        print(f"  readability {float(rho):.2f}: {r['case'][:48]}; cutoff {r['cutoff']:.3f}, bluff frequency {r['beta']:.3f}")


if __name__ == "__main__":
    main()
