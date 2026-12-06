#!/usr/bin/env python3
"""Bluff-frequency calculator for a repeated Duke Tax in three-player Coup.

Nothing here is a measured fact about real play.  The result depends on inputs that must come from
observation: how often a player who really holds the card looks nervous (`--true-rate`), how often
a bluffer does (`--bluff-scripts`), and what a Tax that stands is worth to a rival in cards
(`--tax-cost`).  Every number printed is a function of those, so replace the defaults.

Model.  Three players: a claimant and two rivals B and C who hold `--hand` cards each from a
`--cards`-card deck with `--duke` Dukes.  The claimant takes Tax `--claims` times in a row.  A
claimant holding a Duke always does.  One holding none does with probability beta (she bluffs).
Each claim shows a public tell, nervous or steady.  A true claimant is nervous with probability
`--true-rate` independently each time.  A bluffer draws one persistent "script" once, with the given
weights, and is nervous with that script's rate each time.  Rivals see how many claims looked nervous
and their own Dukes.  B decides first, and a challenge by B pre-empts C.  A caught bluff is worth
1 card to the challenger and `--free-ride` to a rival who did not challenge; a wrong challenge
costs the challenger `--wrong-challenge` cards; a Tax that stands costs each rival `--tax-cost`
cards.  A bluff nets the claimant `--gain` if it stands and -1 if caught (default: the rival's
cost).  Equilibrium: rivals best-respond, mixing where indifferent, and the claimant is
indifferent between bluffing and not.

Output: the cutoff (the largest bluff frequency for which bluffing does not lose, against any
pure rival equilibrium), the equilibrium bluff frequency and rival challenge probabilities when
the structure is one of the two this script solves, and the largest regret over every history,
rival and count (zero means it is an equilibrium of the model).  `--sensitivity` varies the tell
rates.

    python3 coup_bluff_calc.py --cards 15 --duke 3 --true-rate 3/8 \
        --bluff-scripts 3/10:1/2,9/10:1/2 --tax-cost 1/10 --sensitivity
"""
import argparse
from fractions import Fraction as F
from math import comb

from coupled_audit import hands, tables, utilities


class TellModel:
    """Public tell history of `claims` claims, reduced to the number of nervous ones."""

    def __init__(self, scripts, true_rate, claims=2):
        assert sum(w for w, _ in scripts) == 1, "script weights must sum to 1"
        self.scripts, self.true_rate, self.claims = scripts, true_rate, claims
        self.histories = list(range(claims + 1))

    def like(self, k, bluff):
        n, c = self.claims, comb(self.claims, k)
        if bluff:
            return sum(w * c * b**k * (1 - b)**(n - k) for w, b in self.scripts)
        return c * self.true_rate**k * (1 - self.true_rate)**(n - k)


def pure_profiles(W, tabs, tell, k, beta, K, L, s):
    lf, lt = beta * tell.like(k, True), tell.like(k, False)
    out = []
    for pB in tabs:
        for pC in tabs:
            ub, uc, _ = utilities(W, True, lf, lt, F(1), L, K, s, pB, pC)
            if all(utilities(W, True, lf, lt, F(1), L, K, s, q, pC)[0] <= ub for q in tabs) and \
               all(utilities(W, True, lf, lt, F(1), L, K, s, pB, q)[1] <= uc for q in tabs):
                out.append(([0.0 if v else 1.0 for v in pB.values()],
                            [0.0 if v else 1.0 for v in pC.values()]))
    return out  # challenge probabilities by own number of Dukes


def survival(Wf, qB, qC):
    num = sum(p * (1 - qB[b]) * (1 - qC[c]) for (c0, b, c), p in Wf if c0 == 0)
    return num / sum(p for (c0, b, c), p in Wf if c0 == 0)


def claimant_payoff(Wf, tell, profile, gain):
    tot = 0.0
    for k in tell.histories:
        s = survival(Wf, *profile[k])
        tot += float(tell.like(k, True)) * (gain * s - (1 - s))
    return tot


def pure_payoff_range(Wf, W, tabs, tell, beta, K, L, gain, s):
    """Least and most favourable claimant payoff over pure rival equilibria."""
    lo = hi = 0.0
    for k in tell.histories:
        vals = []
        for qB, qC in pure_profiles(W, tabs, tell, k, beta, K, L, s):
            sv = survival(Wf, qB, qC)
            vals.append(float(gain) * sv - (1 - sv))
        lo += float(tell.like(k, True)) * min(vals)
        hi += float(tell.like(k, True)) * max(vals)
    return lo, hi


def eus(Wf, tell, k, beta, K, L, qB, qC, s):
    lf, lt = float(beta * tell.like(k, True)), float(tell.like(k, False))
    B = [[0.0, 0.0] for _ in qB]
    C = [[0.0, 0.0] for _ in qC]
    for (c0, b, c), p in Wf:
        false = c0 == 0
        w = p * (lf if false else lt)
        B[b][0] += w * (1 if false else -float(L))
        B[b][1] += w * (qC[c] * float(s) + (1 - qC[c]) * -float(K)) if false else w * -float(K)
        wc = w * (1 - qB[b])
        C[c][0] += wc * (1 if false else -float(L))
        C[c][1] += wc * -float(K)
    return B, C


def max_regret(Wf, tell, beta, K, L, profile, s):
    worst = 0.0
    for k in tell.histories:
        qB, qC = profile[k]
        B, C = eus(Wf, tell, k, beta, K, L, qB, qC, s)
        for q, E in ((qB, B), (qC, C)):
            for i in range(len(q)):
                worst = max(worst, max(E[i]) - (q[i] * E[i][0] + (1 - q[i]) * E[i][1]))
    return worst


def solve(N, m, r, tell, K, L, gain, s=F(1)):
    W = list(hands(N, m, r, 2))
    Wf = [(c, float(p)) for c, p in W]
    tabs = tables(r, m)
    rng = lambda beta: pure_payoff_range(Wf, W, tabs, tell, beta, K, L, gain, s)
    lo, hi = F(1, 1000), F(1)
    if rng(hi)[0] >= 0:
        return dict(case="bluffing pays at any frequency", beta=1.0, cutoff=1.0)
    if rng(lo)[0] < 0:
        return dict(case="bluffing does not pay even when very rare", beta=0.0, cutoff=0.0)
    for _ in range(40):
        mid = (lo + hi) / 2
        if rng(mid)[0] >= 0:
            lo = mid
        else:
            hi = mid
    cutoff, d = lo, F(1, 10**9)
    below = {k: pure_profiles(W, tabs, tell, k, cutoff - d, K, L, s) for k in tell.histories}
    above = {k: pure_profiles(W, tabs, tell, k, cutoff + d, K, L, s) for k in tell.histories}
    flips = [k for k in tell.histories if sorted(map(repr, below[k])) != sorted(map(repr, above[k]))]
    base = {k: below[k][0] for k in tell.histories}
    out = dict(cutoff=float(cutoff), beta=float(cutoff), flips=flips)
    if len(flips) != 1:
        return {**out, "case": "several histories flip at the cutoff: only the cutoff is solved"}
    ks = flips[0]
    changed = set()
    for qB, qC in above[ks]:
        for i, (a, b) in enumerate(zip(qB, base[ks][0])):
            if a != b: changed.add(("B", i))
        for i, (a, b) in enumerate(zip(qC, base[ks][1])):
            if a != b: changed.add(("C", i))
    out["flipping decisions"] = sorted(changed)

    def profile_with(mix):
        prof = {k: ([*v[0]], [*v[1]]) for k, v in base.items()}
        for (who, i), x in mix.items():
            prof[ks][0 if who == "B" else 1][i] = x
        return prof

    if len(changed) == 1:  # one rival's decision flips: equilibrium at the cutoff
        (who, i), = changed
        f0 = claimant_payoff(Wf, tell, profile_with({(who, i): 0.0}), gain)
        f1 = claimant_payoff(Wf, tell, profile_with({(who, i): 1.0}), gain)
        x = -f0 / (f1 - f0) if f1 != f0 else None
        if x is None or not 0 <= x <= 1:
            return {**out, "case": "one decision flips but no mix makes the claimant indifferent"}
        prof = profile_with({(who, i): x})
        return {**out, "case": "one rival's decision flips; equilibrium at the cutoff", "mix": {(who, i): x}, "profile": prof,
                "regret": max_regret(Wf, tell, cutoff, K, L, prof, s), "payoff": claimant_payoff(Wf, tell, prof, gain)}
    counts = {i for _, i in changed}
    if len(changed) == 2 and len(counts) == 1 and {w for w, _ in changed} == {"B", "C"}:
        (i,) = counts  # both rivals volunteer at the same count: they mix and beta rises a little
        def mixed(beta):
            lf, lt = float(beta * tell.like(ks, True)), float(tell.like(ks, False))
            qB0, qC0 = base[ks]
            def diffB(y):
                dd = 0.0
                q = [*qC0]; q[i] = y
                for (c0, b, c), p in Wf:
                    if b != i: continue
                    w = p * (lf if c0 == 0 else lt)
                    dd += w * (1 if c0 == 0 else -float(L)) - (w * (q[c] * float(s) + (1 - q[c]) * -float(K)) if c0 == 0 else -float(K) * w)
                return dd
            def diffC(x):
                dd = 0.0
                q = [*qB0]; q[i] = x
                for (c0, b, c), p in Wf:
                    if c != i: continue
                    w = p * (lf if c0 == 0 else lt) * (1 - q[b])
                    dd += w * (1 if c0 == 0 else -float(L)) + float(K) * w
                return dd
            y = -diffB(0.0) / (diffB(1.0) - diffB(0.0))
            x = -diffC(0.0) / (diffC(1.0) - diffC(0.0))
            return x, y
        def pay_at(beta):
            x, y = mixed(beta)
            if not (0 <= x <= 1 and 0 <= y <= 1):
                return None
            return claimant_payoff(Wf, tell, profile_with({("B", i): x, ("C", i): y}), gain), x, y
        a, c = float(cutoff) + 1e-7, float(cutoff) + 0.03
        if pay_at(a) is None or pay_at(a)[0] < 0:
            return {**out, "case": "volunteer structure, but no sign change just above the cutoff"}
        for _ in range(60):
            mid = (a + c) / 2
            pm = pay_at(mid)
            if pm is not None and pm[0] >= 0:
                a = mid
            else:
                c = mid
        val, x, y = pay_at(a)
        prof = profile_with({("B", i): x, ("C", i): y})
        return {**out, "case": "two rivals volunteer and mix; the bluff frequency is a little above the cutoff",
                "beta": a, "mix": {("B", i): x, ("C", i): y}, "profile": prof,
                "regret": max_regret(Wf, tell, F(a).limit_denominator(10**9), K, L, prof, s), "payoff": val}
    return {**out, "case": "a flip pattern this script does not solve: only the cutoff is reported"}


def show(label, r):
    line = f"{label}: {r['case']}; cutoff {r['cutoff']:.3f}, bluff frequency {r['beta']:.3f}"
    if "mix" in r:
        line += "; challenge probabilities " + ", ".join(
            f"{who} with {i} Duke(s) {x:.3f}" for (who, i), x in sorted(r["mix"].items()))
        line += f"; largest regret {r['regret']:.0e}"
    print(line, flush=True)


def parse_scripts(text):
    out = []
    for part in text.split(","):
        rate, _, weight = part.partition(":")
        out.append((F(weight) if weight else None, F(rate)))
    if out[0][0] is None:
        out = [(F(1, len(out)), rate) for _, rate in out]
    return [(w, rate) for w, rate in out]


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cards", type=int, default=15)
    ap.add_argument("--duke", type=int, default=3, help="number of Dukes in the deck")
    ap.add_argument("--hand", type=int, default=2)
    ap.add_argument("--claims", type=int, default=2, help="consecutive Tax claims in the history")
    ap.add_argument("--true-rate", default="3/8", help="P(nervous) for a true claimant, each claim")
    ap.add_argument("--bluff-scripts", default="3/10:1/2,9/10:1/2",
                    help="a bluffer's persistent nervous rates as rate:weight pairs, comma separated")
    ap.add_argument("--tax-cost", default="1/10", help="K: what a Tax that stands costs a rival, in cards")
    ap.add_argument("--wrong-challenge", default="1", help="L: what a wrong challenge costs, in cards")
    ap.add_argument("--free-ride", default="1", help="s: a rival's gain when someone else catches the bluff")
    ap.add_argument("--gain", default=None, help="claimant's gain when a bluff stands (default: tax cost)")
    ap.add_argument("--sensitivity", action="store_true", help="repeat for other tell rates")
    args = ap.parse_args()
    K, L, s = F(args.tax_cost), F(args.wrong_challenge), F(args.free_ride)
    gain = F(args.gain) if args.gain else K
    scripts, a = parse_scripts(args.bluff_scripts), F(args.true_rate)
    run = lambda sc, aa, label: show(label, solve(args.cards, args.duke, args.hand,
                                                  TellModel(sc, aa, args.claims), K, L, gain, s))
    run(scripts, a, "inputs")
    if args.sensitivity:
        for da in (-F(1, 10), F(1, 10)):
            if 0 < a + da < 1:
                run(scripts, a + da, f"true-claimant nervous rate {float(a + da):.3f}")
        mid = [(w, (b + a) / 2) for w, b in scripts]
        run(mid, a, "bluffer rates moved halfway to the true rate")
        run([(w, a) for w, _ in scripts], a, "tell carries no information")
        run([(F(1), sum(w * b for w, b in scripts))], a, "bluffer has one script (same mean rate)")
