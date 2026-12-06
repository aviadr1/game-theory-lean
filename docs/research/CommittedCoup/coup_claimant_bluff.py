#!/usr/bin/env python3
"""How often can a claimant with no Duke bluff a repeated Tax before the rivals' challenges make it lose?

Extends coup_challenge_instance.py by letting the claimant choose.  A claimant holding no Duke
bluffs, taking Tax twice, with probability beta; one holding a Duke always does.  The two tell
likelihoods are the persistent-load ones of ThreeSeatHistory.md: a bluffer has a nervous rate
3/10 or 9/10 (equally likely, drawn once), a true claimant 3/8, independently each time.  Rivals B
and C see the four-valued history and choose to challenge, as in coup_challenge_instance.py
(stakes in cards: a caught bluff is worth 1 to the challenger, a wrong challenge costs L, a Tax
that stands costs each rival K).  Bluffing nets the claimant `gain` if the bluff survives and -1
if it is caught.  Prints the largest beta for which bluffing has non-negative expected payoff
(under the least favourable and the most favourable rival pure equilibrium; they coincide).
"""
from fractions import Fraction as F
from itertools import product

from coupled_audit import hands, tables, utilities

B1, B2, A = F(3, 10), F(9, 10), F(3, 8)
HISTORIES = list(product((True, False), repeat=2))


def lik_false(h):
    one = lambda b: (b if h[0] else 1 - b) * (b if h[1] else 1 - b)
    return (one(B1) + one(B2)) / 2


def lik_true(h):
    return (A if h[0] else 1 - A) * (A if h[1] else 1 - A)


def survivals(W, tabs, h, beta, K, L, s=F(1)):
    """Fraud-survival values over all pure rival equilibria after history h."""
    lf, lt = beta * lik_false(h), lik_true(h)
    base = sum(p * lf for c, p in W if c[0] == 0)
    out = set()
    for pB in tabs:
        for pC in tabs:
            ub, uc, sv = utilities(W, True, lf, lt, F(1), L, K, s, pB, pC)
            if all(utilities(W, True, lf, lt, F(1), L, K, s, q, pC)[0] <= ub for q in tabs) and \
               all(utilities(W, True, lf, lt, F(1), L, K, s, pB, q)[1] <= uc for q in tabs):
                out.add(sv / base)
    return out


def payoff_range(W, tabs, beta, K, L, gain):
    lo = hi = F(0)
    for h in HISTORIES:
        pay = [gain * x - (1 - x) for x in survivals(W, tabs, h, beta, K, L)]
        lo += lik_false(h) * min(pay)
        hi += lik_false(h) * max(pay)
    return lo, hi


def max_profitable_beta(N, m, K, L, gain, r=2, steps=7):
    W = list(hands(N, m, r, 2))
    tabs = tables(r, m)
    result = []
    for idx in (0, 1):
        lo, hi = F(1, 100), F(1)
        if payoff_range(W, tabs, lo, K, L, gain)[idx] < 0:
            result.append(None)
            continue
        for _ in range(steps):
            mid = (lo + hi) / 2
            if payoff_range(W, tabs, mid, K, L, gain)[idx] >= 0:
                lo = mid
            else:
                hi = mid
        result.append(round(float(lo), 3))
    return tuple(result)


if __name__ == "__main__":
    print("largest bluff frequency beta (when holding no Duke) with non-negative payoff: (least, most favourable rival equilibrium)")
    for label, N, m, K, L, gain in [
            ("15 cards, 3 Dukes, K=1/10, gain=K", 15, 3, F(1, 10), F(1), F(1, 10)),
            ("15 cards, 3 Dukes, K=3/7, gain=K", 15, 3, F(3, 7), F(1), F(3, 7)),
            ("15 cards, 3 Dukes, K=1/10, gain=2K/3 (Tax vs Income)", 15, 3, F(1, 10), F(1), F(1, 15)),
            ("15 cards, 3 Dukes, K=3/7, gain=2K/3", 15, 3, F(3, 7), F(1), F(2, 7)),
            ("wrong challenge costs 2, K=1/10", 15, 3, F(1, 10), F(2), F(1, 10)),
            ("12 cards, 3 Dukes, K=1/10", 12, 3, F(1, 10), F(1), F(1, 10)),
            ("20 cards, 4 Dukes, K=1/10", 20, 4, F(1, 10), F(1), F(1, 10))]:
        print(f"{label}: {max_profitable_beta(N, m, K, L, gain)}", flush=True)
