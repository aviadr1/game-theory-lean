#!/usr/bin/env python3
"""The mixed equilibrium of the Coup second-Tax game with a choosing claimant.

coup_claimant_bluff.py shows a claimant with no Duke can bluff the repeated Tax only up to a cutoff
frequency.  Here the full equilibrium is solved: the claimant bluffs with probability beta when she
holds no Duke (a Duke-holder always takes the Tax), the rivals B and C see the four-valued tell
history, and a rival whose best response flips mixes.  At the cutoff the only decision that flips is
a rival holding exactly one Duke after the history nervous-nervous; the claimant's indifference
pins its challenge probability.  The script solves the two cases that occur, then checks the whole
profile: every pass or challenge is a best response, for every history, rival and count, and the
claimant is indifferent.

Stakes in cards, as in coup_challenge_instance.py: a caught bluff is worth 1 to the challenger, a
wrong challenge costs L, a Tax that stands costs each rival K, and the free ride on a caught bluff
is worth s = 1.  The claimant nets `gain` if the bluff survives and -1 if it is caught.
"""
from fractions import Fraction as F

from coup_claimant_bluff import HISTORIES, lik_false, lik_true, payoff_range
from coupled_audit import hands, tables, utilities

NN = (True, True)


def pure_profiles(W, tabs, h, beta, K, L, s=F(1)):
    lf, lt = beta * lik_false(h), lik_true(h)
    out = []
    for pB in tabs:
        for pC in tabs:
            ub, uc, _ = utilities(W, True, lf, lt, F(1), L, K, s, pB, pC)
            if all(utilities(W, True, lf, lt, F(1), L, K, s, q, pC)[0] <= ub for q in tabs) and \
               all(utilities(W, True, lf, lt, F(1), L, K, s, pB, q)[1] <= uc for q in tabs):
                out.append(([0.0 if v else 1.0 for v in pB.values()], [0.0 if v else 1.0 for v in pC.values()]))
    return out  # challenge probabilities by own number of Dukes


def eus(Wf, h, beta, K, L, qB, qC, s=1.0):
    """(challenge, pass) expected utilities of B and of C at each own count, given challenge probs."""
    lf, lt = float(beta * lik_false(h)), float(lik_true(h))
    B = [[0.0, 0.0] for _ in qB]
    C = [[0.0, 0.0] for _ in qC]
    for (c0, b, c), p in Wf:
        false = c0 == 0
        w = p * (lf if false else lt)
        B[b][0] += w * (1 if false else -L)
        B[b][1] += w * (qC[c] * s + (1 - qC[c]) * (-K)) if false else w * (-K)
        wc = w * (1 - qB[b])
        C[c][0] += wc * (1 if false else -L)
        C[c][1] += wc * (-K)
    return B, C


def survival(Wf, qB, qC):
    num = sum(p * (1 - qB[b]) * (1 - qC[c]) for (c0, b, c), p in Wf if c0 == 0)
    return num / sum(p for (c0, b, c), p in Wf if c0 == 0)


def claimant_payoff(Wf, profile, gain):
    return sum(float(lik_false(h)) * (gain * survival(Wf, *profile[h]) - (1 - survival(Wf, *profile[h])))
               for h in HISTORIES)


def max_regret(Wf, beta, K, L, profile):
    worst = 0.0
    for h in HISTORIES:
        qB, qC = profile[h]
        B, C = eus(Wf, h, beta, K, L, qB, qC)
        for q, E in ((qB, B), (qC, C)):
            for i in range(len(q)):
                worst = max(worst, max(E[i]) - (q[i] * E[i][0] + (1 - q[i]) * E[i][1]))
    return worst


def solve(N, m, K, L, gain, r=2):
    W = list(hands(N, m, r, 2))
    Wf = [(c, float(p)) for c, p in W]
    tabs = tables(r, m)
    lo, hi = F(1, 100), F(1)
    for _ in range(40):
        mid = (lo + hi) / 2
        if payoff_range(W, tabs, mid, K, L, gain)[0] >= 0:
            lo = mid
        else:
            hi = mid
    cutoff, d = lo, F(1, 10**9)
    below = {h: pure_profiles(W, tabs, h, cutoff - d, K, L) for h in HISTORIES}
    above = {h: pure_profiles(W, tabs, h, cutoff + d, K, L) for h in HISTORIES}
    flips = [h for h in HISTORIES if set(map(repr, below[h])) != set(map(repr, above[h]))]
    base = {h: below[h][0] for h in HISTORIES}
    assert flips == [NN], flips
    qB0, qC0 = base[NN]
    one = 1  # the count that flips: one Duke
    def with_mix(x, y, beta):
        prof = {h: (list(a), list(b)) for h, (a, b) in base.items()}
        prof[NN] = ([*qB0[:one], x, *qB0[one + 1:]], [*qC0[:one], y, *qC0[one + 1:]])
        return prof
    # Case 1: only B flips (C already challenges at one Duke): equilibrium at the cutoff.
    if qC0[one] == 1.0:
        f0 = claimant_payoff(Wf, with_mix(0.0, 1.0, cutoff), gain)
        f1 = claimant_payoff(Wf, with_mix(1.0, 1.0, cutoff), gain)
        x = -f0 / (f1 - f0)
        prof = with_mix(x, 1.0, cutoff)
        return dict(case="one rival flips", beta=float(cutoff), cutoff=float(cutoff), B=x, C=1.0,
                    regret=max_regret(Wf, cutoff, K, L, prof), payoff=claimant_payoff(Wf, prof, gain))
    # Case 2: both rivals with one Duke mix (volunteer's dilemma); beta* is a little above the cutoff.
    def mixed(beta):
        lf, lt = float(beta * lik_false(NN)), float(lik_true(NN))
        def diffB(y):
            d = 0.0
            for (c0, b, c), p in Wf:
                if b != one: continue
                q = [qC0[0], y, qC0[2]]
                w = p * (lf if c0 == 0 else lt)
                d += w * (1 if c0 == 0 else -L) - (w * (q[c] + (1 - q[c]) * -float(K)) if c0 == 0 else -float(K) * w)
            return d
        def diffC(x):
            d = 0.0
            for (c0, b, c), p in Wf:
                if c != one: continue
                q = [qB0[0], x, qB0[2]]
                w = p * (lf if c0 == 0 else lt) * (1 - q[b])
                d += w * (1 if c0 == 0 else -L) + float(K) * w
            return d
        y = -diffB(0.0) / (diffB(1.0) - diffB(0.0))
        x = -diffC(0.0) / (diffC(1.0) - diffC(0.0))
        return x, y
    def payoff_at(beta):
        x, y = mixed(beta)
        return claimant_payoff(Wf, with_mix(x, y, beta), gain), x, y
    a, c = float(cutoff) + 1e-7, float(cutoff) + 0.03
    for _ in range(60):
        mid = (a + c) / 2
        if payoff_at(mid)[0] >= 0:
            a = mid
        else:
            c = mid
    val, x, y = payoff_at(a)
    prof = with_mix(x, y, a)
    return dict(case="two rivals mix", beta=a, cutoff=float(cutoff), B=x, C=y,
                regret=max_regret(Wf, F(a).limit_denominator(10**9), K, L, prof), payoff=val)


if __name__ == "__main__":
    for label, N, m, K, L, gain in [("15 cards, 3 Dukes, K=1/10, L=1", 15, 3, F(1, 10), F(1), F(1, 10)),
                                    ("15 cards, 3 Dukes, K=1/10, L=2", 15, 3, F(1, 10), F(2), F(1, 10)),
                                    ("15 cards, 3 Dukes, K=3/7, L=1", 15, 3, F(3, 7), F(1), F(2, 7))]:
        r = solve(N, m, K, L, gain)
        print(f"{label}: {r['case']}; bluff frequency {r['beta']:.4f} (cutoff {r['cutoff']:.4f}); "
              f"a rival with one Duke after nervous-nervous challenges: B {r['B']:.3f}, C {r['C']:.3f}; "
              f"max regret {r['regret']:.1e}, claimant payoff {r['payoff']:+.1e}", flush=True)
