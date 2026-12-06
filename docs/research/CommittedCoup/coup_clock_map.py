#!/usr/bin/env python3
"""The bluff map of Coup over the clock.

For every public state (c, o, i, j) -- the claimant's coins and cards, the other player's coins and cards --
the clock fixes the stakes of a Duke claim (coup_clock_bluff.py): K = Delta / kappa, with Delta in {0, 1}
the turns a Tax saves over an Income (ClockRace.lean, tax_quantum) and kappa the turns a card is worth.
coup_bluff_calc.py then gives the equilibrium of the claim for those stakes and the tell model.

Per state it reports the stakes K, the equilibrium bluff frequency of a Duke-less claimant, and the value
of really holding the Duke, in cards: K plus the chance a true claim is wrongly challenged times 1
(the challenger loses a card).  A Duke-less claimant is indifferent between bluffing and an Income, so her
value is the Income value, 0 here.  The states are grouped by their stakes; each group is a phase.

Assumption: the claim is played against two rivals as in coup_bluff_calc.py, holding two cards each;
only the stakes K depend on the state.
"""
import argparse
from fractions import Fraction as F

import coup_bluff_calc as cc
from coup_clock_bluff import stakes, read


def true_claim_challenge(res, tell, Wf):
    """Chance a true claim is challenged at the equilibrium profile (history-weighted)."""
    prof = res.get("profile")
    if not prof:
        return None
    tot = ch = 0.0
    for k in tell.histories:
        qB, qC = prof[k]
        lt = float(tell.like(k, False))
        for (c0, b, c), p in Wf:
            if c0 > 0:
                tot += lt * p
                ch += lt * p * (1 - (1 - qB[b]) * (1 - qC[c]))
    return ch / tot


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--true-rate", default="3/8")
    ap.add_argument("--bluff-scripts", default="3/10:1/2,9/10:1/2")
    ap.add_argument("--readability", default="1")
    ap.add_argument("--cards", type=int, default=15)
    ap.add_argument("--duke", type=int, default=3)
    a = ap.parse_args()
    scripts, tr = read(cc.parse_scripts(a.bluff_scripts), F(a.true_rate), F(a.readability))
    tell = cc.TellModel(scripts, tr, 2)
    W = list(cc.hands(a.cards, a.duke, 2, 2))
    Wf = [(c, float(p)) for c, p in W]
    phases = {}
    for i in (1, 2):
        for j in (1, 2):
            for c in range(0, 10):
                if 7 * j <= c:
                    continue
                for o in range(0, 10):
                    delta, kappa, K = stakes(c, o, i, j)
                    phases.setdefault(K, []).append((c, o, i, j))
    print(f"{len(phases)} distinct stakes K over {sum(len(v) for v in phases.values())} states "
          f"(tell model: true rate {float(tr):.3f}, readability {a.readability})")
    print(f"{'K':>6} {'states':>7} {'bluff frequency':>16} {'P(true claim challenged)':>25} {'Duke claim value':>17}")
    for K in sorted(phases):
        n = len(phases[K])
        if K == 0:
            print(f"{str(K):>6} {n:>7} {'0 (no gain)':>16} {'':>25} {'0':>17}")
            continue
        res = cc.solve(a.cards, a.duke, 2, tell, K, F(1), K)
        ch = true_claim_challenge(res, tell, Wf)
        val = float(K) + (ch if ch is not None else 0)
        print(f"{str(K):>6} {n:>7} {res['beta']:>16.3f} "
              f"{('%.3f' % ch) if ch is not None else 'cutoff only':>25} "
              f"{('%.3f' % val) if ch is not None else '':>17}", flush=True)


if __name__ == "__main__":
    main()
