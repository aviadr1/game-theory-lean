#!/usr/bin/env python3
"""Exact-rational sweep for Conjecture 3A.2: simultaneous vs sequential auditing.

Model.  A pool of N cards holds m claim cards.  The claimant and each of n
observers receive r cards without replacement.  The claim is true iff the claimant
holds a claim card.  One public tell is shown after the claim: nervous with
probability f if the claim is false and t if true.  Each observer knows only their
own cards, the tell, and (in the sequential protocol) earlier public passes.  An
observer challenges iff their posterior probability that the claim is false is
strictly above 1/2.  The statistic is P(every observer passes | claim false).

Simultaneous: each observer ignores the others' actions.
Sequential:   observer k conditions on observers 1..k-1 having passed.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
import sys


def hands(N, m, r, n):
    """Yield (counts of claim cards per player, probability), player 0 = claimant."""
    total = comb(N, r)
    # ordered deal of n+1 hands of r cards
    def rec(k, remN, remM, acc, p):
        if k == n + 1:
            yield tuple(acc), p
            return
        for c in range(0, min(r, remM) + 1):
            ways = comb(remM, c) * comb(remN - remM, r - c)
            if r - c > remN - remM:
                continue
            yield from rec(k + 1, remN - r, remM - c, acc + [c], p * F(ways, comb(remN, r)))
    yield from rec(0, N, m, [], F(1))


def run(N, m, r, n, f, t):
    worlds = list(hands(N, m, r, n))
    out = {}
    for mode in ("sim", "seq"):
        surv = F(0)
        base = F(0)
        for tell in (True, False):
            lf = f if tell else 1 - f  # P(tell | false)
            lt = t if tell else 1 - t
            # decision of observer k as a function of (own count, set of earlier
            # passes assumed in `mode`): compute posterior bluff prob.
            def passes_given(k, own, history_counts):
                """Does observer k (own count) pass, given public passes of 1..k-1
                (sequential) or ignoring them (simultaneous)?"""
                bl = tr = F(0)
                for cnt, p in worlds:
                    if cnt[k] != own:
                        continue
                    if mode == "seq" and not all(history_counts[j](cnt[j]) for j in range(1, k)):
                        continue
                    if cnt[0] == 0:
                        bl += p * lf
                    else:
                        tr += p * lt
                if bl + tr == 0:
                    return True
                return bl <= tr  # challenge iff bluff posterior > 1/2
            # build pass predicates recursively
            pred = {}
            for k in range(1, n + 1):
                table = {}
                for own in range(0, min(r, m) + 1):
                    table[own] = passes_given(k, own, pred)
                pred[k] = (lambda tb: (lambda c: tb[c]))(table)
            for cnt, p in worlds:
                if cnt[0] != 0:
                    continue
                prob_false = p * lf
                if all(pred[k](cnt[k]) for k in range(1, n + 1)):
                    surv += prob_false
                base += prob_false
        out[mode] = surv / base
    return out


if __name__ == "__main__":
    print("N m r n f t | simultaneous  sequential  seq-sim")
    rows = []
    for (N, m, r, n) in [(13, 3, 2, 2), (15, 3, 2, 2), (15, 5, 2, 2), (12, 4, 2, 3),
                         (12, 3, 1, 3), (16, 4, 1, 4), (20, 4, 2, 3), (20, 6, 2, 3)]:
        for f, t in [(F(3, 5), F(3, 8)), (F(9, 10), F(3, 10)), (F(7, 10), F(1, 2)),
                     (F(1, 2), F(1, 2)), (F(4, 5), F(1, 5))]:
            res = run(N, m, r, n, f, t)
            d = res["seq"] - res["sim"]
            rows.append((N, m, r, n, f, t, res["sim"], res["seq"], d))
            print(N, m, r, n, f, t, "|", float(res["sim"]), float(res["seq"]), float(d))
    neg = [x for x in rows if x[-1] < 0]
    print("rows with sequential < simultaneous:", len(neg), "of", len(rows))
