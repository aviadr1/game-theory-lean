#!/usr/bin/env python3
"""Check, on the calculator, the two laws proved in BluffScaling.lean.

1. Stakes law: the break-even bluff frequency times (1 + K) / (L - K) does not change with K or L
   (the rivals' decisions depend on the stakes only through z = (1 + K) beta lambda / (L - K)).
2. Claimant law: at the equilibrium, the claimant's weighted average chance of being caught is
   g / (1 + g), where g is her gain when the bluff stands.

The checks hold for the structures the calculator solves (see its output).  Run with the same
deck and tell options as coup_bluff_calc.py.
"""
import argparse
from fractions import Fraction as F

import coup_bluff_calc as cc


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cards", type=int, default=15)
    ap.add_argument("--duke", type=int, default=3)
    ap.add_argument("--hand", type=int, default=2)
    ap.add_argument("--claims", type=int, default=2)
    ap.add_argument("--true-rate", default="3/8")
    ap.add_argument("--bluff-scripts", default="3/10:1/2,9/10:1/2")
    a = ap.parse_args()
    tell = cc.TellModel(cc.parse_scripts(a.bluff_scripts), F(a.true_rate), a.claims)
    print("stakes law: cutoff * (1 + K) / (L - K)")
    for K, L in [(F(1, 10), F(1)), (F(1, 10), F(2)), (F(1, 20), F(1)), (F(3, 20), F(3, 2))]:
        r = cc.solve(a.cards, a.duke, a.hand, tell, K, L, K)
        print(f"  K={K} L={L}: {r['cutoff'] * float(1 + K) / float(L - K):.4f}  ({r['case'][:40]})")
    print("claimant law: weighted caught probability against g / (1 + g)")
    W = list(cc.hands(a.cards, a.duke, a.hand, 2))
    Wf = [(c, float(p)) for c, p in W]
    for g in (F(1, 20), F(1, 10), F(1, 5)):
        r = cc.solve(a.cards, a.duke, a.hand, tell, F(1, 10), F(1), g)
        if "mix" not in r:
            print(f"  g={g}: {r['case']}")
            continue
        profile = r["profile"]
        caught = sum(float(tell.like(k, True)) * (1 - cc.survival(Wf, *profile[k])) for k in tell.histories)
        print(f"  g={g}: caught {caught:.4f}  g/(1+g) {float(g / (1 + g)):.4f}")


def mixing_closed_form(cards=15, duke=3, hand=2, claims=2, true_rate=F(3, 8),
                       scripts=((F(1, 2), F(3, 10)), (F(1, 2), F(9, 10)))):
    """Third law: at a volunteer's-dilemma equilibrium the two mixes have the closed form of
    mix_first / mix_second in BluffScaling.lean (rival with one Duke after the flipping history)."""
    tell = cc.TellModel(list(scripts), true_rate, claims)
    W = list(cc.hands(cards, duke, hand, 2))
    Wf = [(c, float(p)) for c, p in W]
    S = lambda f: sum(p for (c0, b, c), p in Wf if f(c0, b, c))
    print("mixing closed form: calculator vs mix_first / mix_second")
    for K, L, g in [(F(1, 10), F(1), F(1, 10)), (F(1, 10), F(1), F(1, 5)), (F(1, 10), F(2), F(1, 10))]:
        r = cc.solve(cards, duke, hand, tell, K, L, g)
        if "mix" not in r or len(r["mix"]) != 2:
            continue
        ks = r["flips"][0]
        z = (1 + float(K)) * r["beta"] * float(tell.like(ks, True) / tell.like(ks, False)) / float(L - K)
        a = S(lambda c0, b, c: c0 == 0 and b == 1 and c == 0)
        m = S(lambda c0, b, c: c0 == 0 and b == 1 and c == 1)
        t = S(lambda c0, b, c: c0 > 0 and b == 1)
        a2 = S(lambda c0, b, c: c0 == 0 and c == 1 and b == 0)
        m2 = S(lambda c0, b, c: c0 == 0 and c == 1 and b == 1)
        t2 = S(lambda c0, b, c: c0 > 0 and c == 1 and b == 0)
        u2 = S(lambda c0, b, c: c0 > 0 and c == 1 and b == 1)
        y = 1 + (z * a - t) / (z * m)
        x = 1 + (z * a2 - t2) / (z * m2 - u2)
        print(f"  K={K} L={L} g={g}: calculator B {r['mix'][('B', 1)]:.4f} C {r['mix'][('C', 1)]:.4f}; "
              f"closed form B {x:.4f} C {y:.4f}")


if __name__ == "__main__":
    main()
    mixing_closed_form()
