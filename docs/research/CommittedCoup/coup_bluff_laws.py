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


if __name__ == "__main__":
    main()
