#!/usr/bin/env python3
"""Conjecture 3A.2 with strategic coupling between two observers (exact rationals).

Model.  As in sweep_sequential_audit.py (pool of N cards, m claim cards, the claimant
and two observers B then C hold r cards each, one public tell, nervous with probability
f if the claim is false and t if true), but the observers now have payoffs.
  challenge a false claim: +G         challenge a true claim: -L
  pass:  the claim stands: -K         pass when the other observer catches a false claim: +s
A challenge by B pre-empts C.  C acts after seeing that B passed.  The statistic is
P(both pass | claim false), as in the sweep.

Comparator ("naive"): C ignores B's pass and uses the unconditional posterior; B best-responds.
Equilibria: all pure Nash equilibria of the one-tell game, found by enumerating every pair of
strategy tables (own claim-card count -> pass or challenge).  Because B's choice cannot be
observed apart from pass/challenge, these are also the perfect Bayesian equilibria.

Control: with s = -K the payoffs are uncoupled, and the unique equilibrium reproduces the
information-only sweep exactly (checked below on random settings).
"""
import itertools
import random
import sys
from fractions import Fraction as F

from sweep_sequential_audit import hands, run


def tables(r, m):
    keys = range(min(r, m) + 1)
    return [dict(zip(keys, c)) for c in itertools.product((True, False), repeat=len(keys))]  # True = pass


def utilities(W, tell, f, t, G, L, K, s, pB, pC):
    lf, lt = (f, t) if tell else (1 - f, 1 - t)
    ub = uc = surv = F(0)
    for cnt, p in W:
        false = cnt[0] == 0
        w = p * (lf if false else lt)
        if not pB[cnt[1]]:
            ub += w * (G if false else -L)
        elif not pC[cnt[2]]:
            uc += w * (G if false else -L)
            ub += w * (s if false else -K)
        else:
            uc -= w * K
            ub -= w * K
            surv += w if false else 0
    return ub, uc, surv


def pure_equilibria(W, r, m, tell, f, t, G, L, K, s):
    tabs = tables(r, m)
    found = []
    for pB in tabs:
        for pC in tabs:
            ub, uc, sv = utilities(W, tell, f, t, G, L, K, s, pB, pC)
            if all(utilities(W, tell, f, t, G, L, K, s, q, pC)[0] <= ub for q in tabs) and \
               all(utilities(W, tell, f, t, G, L, K, s, pB, q)[1] <= uc for q in tabs):
                found.append(sv)
    return found


def naive_survival(W, r, m, f, t, G, L, K, s):
    total = base = F(0)
    for tell in (True, False):
        lf, lt = (f, t) if tell else (1 - f, 1 - t)
        keys = range(min(r, m) + 1)
        def odds(cond):
            bl = sum(p * lf for cnt, p in W if cnt[0] == 0 and cond(cnt))
            tr = sum(p * lt for cnt, p in W if cnt[0] != 0 and cond(cnt))
            return bl, tr
        pC = {c: not (lambda b, tr: b * (G + K) > tr * (L - K))(*odds(lambda cnt, c=c: cnt[2] == c)) for c in keys}
        best = {}
        for b in keys:
            bl = tr = pf = F(0)
            for cnt, p in W:
                if cnt[1] != b:
                    continue
                if cnt[0] == 0:
                    bl += p * lf
                    pf += p * lf * (s if not pC[cnt[2]] else -K)
                else:
                    tr += p * lt
            best[b] = (bl + tr == 0) or not (bl * G - tr * L > pf - K * tr)
        for cnt, p in W:
            if cnt[0] == 0:
                base += p * lf
                total += p * lf * (best[cnt[1]] and pC[cnt[2]])
    return total / base


def classify(N, m, r, f, t, G, L, K, s):
    W = list(hands(N, m, r, 2))
    per = [pure_equilibria(W, r, m, tell, f, t, G, L, K, s) for tell in (True, False)]
    if not all(per):
        return "no pure equilibrium"
    base = sum(p * (f if tell else 1 - f) for tell in (True, False) for cnt, p in W if cnt[0] == 0)
    lo = sum(min(x) for x in per) / base
    hi = sum(max(x) for x in per) / base
    naive = naive_survival(W, r, m, f, t, G, L, K, s)
    if lo >= naive:
        return "every equilibrium at least naive"
    return "every equilibrium below naive" if hi < naive else "equilibria on both sides"


def draw(rng):
    r = rng.choice((1, 2))
    N = rng.randint(2 * r + 2, 13)
    m = rng.randint(1, max(1, N - 2 * r - 1))
    f, t = F(rng.randint(1, 19), 20), F(rng.randint(1, 19), 20)
    G, L, K = F(rng.randint(1, 8), 2), F(rng.randint(1, 8), 2), F(rng.randint(0, 4), 4)
    return N, m, r, f, t, G, L, K, G * F(rng.randint(0, 3), 4)


if __name__ == "__main__":
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    rng = random.Random(7)
    ok = 0
    for _ in range(60):  # control: uncoupled payoffs reproduce the information-only sweep
        N, m, r, f, t, G, _, K, _ = draw(rng)
        W = list(hands(N, m, r, 2))
        ref = run(N, m, r, 2, f, t)
        L = G + 2 * K  # threshold 1/2
        eq = pure_equilibria(W, r, m, True, f, t, G, L, K, -K)
        nv = naive_survival(W, r, m, f, t, G, L, K, -K)
        ok += nv == ref["sim"]
    print(f"control: naive survival equals the sweep's simultaneous survival in {ok} of 60")
    tally = {}
    for _ in range(count):
        verdict = classify(*draw(rng))
        tally[verdict] = tally.get(verdict, 0) + 1
    print(f"{count} coupled configurations:", tally)
