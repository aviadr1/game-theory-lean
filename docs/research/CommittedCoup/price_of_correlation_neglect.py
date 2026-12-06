#!/usr/bin/env python3
"""Exact-rational exploration of Conjecture 4B.

A claim is false with prior pi and true otherwise.  Two tells follow.  On a true
claim they are i.i.d. nervous with probability a.  On a false claim a persistent
load is drawn once, m-d or m+d with equal probability, and the tells are i.i.d.
given it.  The buyer wins one point for a correct challenge/pass call.  The seller
picks the spread d to minimize the buyer's win probability.

Bayesian buyer: best-responds to the true d.  Naive buyer: best-responds to a
fresh-load model (d = 0) and is then held to that rule.
"""
from fractions import Fraction as F
import sys

PATTERNS = [(1, 1), (1, 0), (0, 1), (0, 0)]


def lik_true(a, p):
    return (a if p[0] else 1 - a) * (a if p[1] else 1 - a)


def lik_false(m, d, p):
    tot = F(0)
    for b in (m - d, m + d):
        tot += (b if p[0] else 1 - b) * (b if p[1] else 1 - b) / 2
    return tot


def value(pi, a, m, d_true, d_model):
    """Buyer win prob using the rule that is best against d_model, evaluated at d_true."""
    win = F(0)
    for p in PATTERNS:
        challenge = pi * lik_false(m, d_model, p) > (1 - pi) * lik_true(a, p)
        win += pi * lik_false(m, d_true, p) if challenge else (1 - pi) * lik_true(a, p)
    return win


def explore(pi, a, m, steps=60):
    dmax = min(m, 1 - m)
    grid = [dmax * F(i, steps) for i in range(steps + 1)]
    bayes = [(value(pi, a, m, d, d), d) for d in grid]
    naive = [(value(pi, a, m, d, F(0)), d) for d in grid]
    return min(bayes), min(naive), bayes[0][0], naive


if __name__ == "__main__":
    print("pi a m | Bayes value (d*) | naive value (d*) | price | naive loss at the Bayesian seller's d*")
    for pi in (F(1, 2), F(3, 5), F(2, 5)):
        for a in (F(3, 10), F(1, 2)):
            for m in (F(3, 5), F(1, 2), F(7, 10)):
                (bv, bd), (nv, nd), b0, naive = explore(pi, a, m)
                fixed = value(pi, a, m, bd, bd) - value(pi, a, m, bd, F(0))
                price = bv - nv
                print(pi, a, m, "|", float(bv), float(bd), "|", float(nv), float(nd), "|",
                      float(price), "|", float(fixed), "| amplifies" if nd > bd else "")
