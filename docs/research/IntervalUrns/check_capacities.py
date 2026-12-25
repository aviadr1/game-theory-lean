"""Exact checks of the statements on capacities in paper.tex (Sections 1.3, 8 and 9).

Loads of independent, nonidentical balls under random log-concave weights or random
capacities are enumerated with fractions. A failed statement raises AssertionError.

Run:  python3 check_capacities.py [seed]        (well under a minute)
"""
import random
import sys
from collections import defaultdict
from fractions import Fraction as Fr
from itertools import combinations, product
from math import exp

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)


def load_law(p, w):
    m, n, law = len(p), len(p[0]), defaultdict(Fr)
    for s in product(range(n), repeat=m):
        q = Fr(1)
        for e, j in enumerate(s):
            q *= p[e][j]
        b = tuple(s.count(j) for j in range(n))
        for j in range(n):
            q *= w[j][b[j]]
        if q:
            law[b] += q
    z = sum(law.values())
    return {b: q / z for b, q in law.items()} if z else None


def weight(m):
    if rng.random() < .6:
        lo = rng.randint(0, m)
        hi = rng.randint(lo, m)
        return [Fr(lo <= k <= hi) for k in range(m + 1)]
    ratios = sorted((Fr(rng.randint(1, 9), rng.randint(1, 9)) for _ in range(m)), reverse=True)
    out = [Fr(1)]
    for r in ratios:
        out.append(out[-1] * r)
    return out


def mean(law, f):
    return sum(q * f(b) for b, q in law.items())


def upsets(points):
    points = list(points)
    return [{q for q in points if any(all(a >= b for a, b in zip(q, g)) for g in gens)}
            for r in (1, 2) for gens in combinations(points, r)]


count = defaultdict(int)
for _ in range(120):
    m, n = rng.randint(2, 5), rng.randint(2, 4)
    p = [[Fr(rng.choice([0, 1, 1, 2, 5, 9])) for _ in range(n)] for _ in range(m)]
    w = [weight(m) for _ in range(n)]
    law = load_law(p, w)
    if not law:
        continue
    count["models"] += 1
    simplex = [b for b in product(range(m + 1), repeat=n) if sum(b) == m]
    for _ in range(3):
        # distance, in moves, to a random set of load vectors: changes by at most 1 per move
        T = rng.sample(simplex, rng.randint(1, min(3, len(simplex))))
        f = lambda b: min(sum(abs(x - y) for x, y in zip(b, t)) // 2 for t in T)
        mu = mean(law, f)
        assert mean(law, lambda b: (f(b) - mu) ** 2) <= m                       # variance
        for a in range(1, m + 1):                                               # tail
            assert float(mean(law, lambda b: f(b) - mu >= a)) <= exp(-a * a / (2 * m)) + 1e-12
        for u in range(n):                                                      # one more slot
            full = mean(law, lambda b: b[u])
            if full:
                assert abs(mean(law, lambda b: f(b) * b[u]) / full - mu) <= 1
        count["concentration"] += 1
    # product bound with rational bases x = e^t > 0, for numbers of full and empty bins
    for x in (Fr(1, 3), Fr(5, 2)):
        caps = [rng.randint(1, m) for _ in range(n)]
        for h in (lambda j, k: k >= caps[j], lambda j, k: k == 0):
            left = mean(law, lambda b: x ** sum(h(j, b[j]) for j in range(n)))
            right = Fr(1)
            for j in range(n):
                right *= mean(law, lambda b: x ** int(h(j, b[j])))
            assert left <= right
            count["product bound"] += 1
    # lower the capacities of a set U of bins: the other loads go up
    U = set(rng.sample(range(n), rng.randint(1, n - 1)))
    new = [list(x) for x in w]
    for u in U:
        c = rng.randint(0, m)
        new[u] = [x if k <= c else Fr(0) for k, x in enumerate(new[u])]
    law2 = load_law(p, new)
    if law2:
        rest = [j for j in range(n) if j not in U]
        sets = upsets({tuple(b[j] for j in rest) for b in list(law) + list(law2)})
        for A in rng.sample(sets, min(40, len(sets))):
            f = lambda b: tuple(b[j] for j in rest) in A
            assert mean(law2, f) >= mean(law, f)
            count["capacity change"] += 1

# two possible loads per bin: the variance is at most r = m - sum of lower bounds
for _ in range(150):
    m, n = rng.randint(2, 5), rng.randint(2, 4)
    p = [[Fr(rng.choice([0, 1, 1, 2, 5, 9])) for _ in range(n)] for _ in range(m)]
    low = [rng.randint(0, 2) for _ in range(n)]
    law, r = load_law(p, [[Fr(lo <= k <= lo + 1) for k in range(m + 1)] for lo in low]), m - sum(low)
    if law and r >= 1:
        simplex = [b for b in product(range(m + 1), repeat=n) if sum(b) == m]
        T = rng.sample(simplex, rng.randint(1, min(3, len(simplex))))
        f = lambda b: min(sum(abs(x - y) for x, y in zip(b, t)) // 2 for t in T)
        mu = mean(law, f)
        assert mean(law, lambda b: (f(b) - mu) ** 2) <= r
        for a in range(1, m + 1):
            assert float(mean(law, lambda b: f(b) - mu >= a)) <= exp(-a * a / (2 * r)) + 1e-12
        count["two loads"] += 1

# balls in one bin u: the X_e are NA, their law increases with the load of u, and if bin u
# has weight 1 the X_e and the loads of the other bins are NA together
def na(law, k, tries):
    """cov <= 0 for random increasing events on disjoint sets of the k coordinates"""
    for _ in range(tries):
        I = set(rng.sample(range(k), rng.randint(1, k - 1)))
        proj = [lambda b, S=S: tuple(b[i] for i in S) for S in (sorted(I), sorted(set(range(k)) - I))]
        ev = []
        for q in proj:
            gens = rng.sample(sorted({q(b) for b in law}), 1)
            ev.append(lambda b, q=q, gens=gens: any(all(x >= y for x, y in zip(q(b), g)) for g in gens))
        A, B = ev
        assert mean(law, lambda b: A(b) and B(b)) <= mean(law, A) * mean(law, B)
        count["one bin, event pairs"] += 1


for _ in range(150):
    m, n = rng.randint(2, 5), rng.randint(2, 4)
    p = [[Fr(rng.choice([0, 1, 1, 2, 5, 9])) for _ in range(n)] for _ in range(m)]
    for free in (False, True):
        w = [weight(m) for _ in range(n)]
        if free:
            w[0] = [Fr(1)] * (m + 1)
        law = defaultdict(Fr)
        for s in product(range(n), repeat=m):
            q = Fr(1)
            for e, j in enumerate(s):
                q *= p[e][j]
            for j in range(n):
                q *= w[j][s.count(j)]
            if q:
                x = tuple(int(j == 0) for j in s)
                law[x + tuple(s.count(j) for j in range(1, n)) if free else x] += q
        z = sum(law.values())
        if not z:
            continue
        law = {b: q / z for b, q in law.items()}
        na(law, m + (n - 1 if free else 0), 25)
        if not free:
            slices = [{b: q for b, q in law.items() if sum(b) == k} for k in range(m + 1)]
            slices = [{b: q / sum(d.values()) for b, q in d.items()} for d in slices if d]
            for lo, hi in zip(slices, slices[1:]):
                for A in rng.sample(upsets(set(lo) | set(hi)), 1):
                    assert mean(lo, lambda b: b in A) <= mean(hi, lambda b: b in A)
                    count["one bin, given its load"] += 1
# necessity: two balls, capacity one in the common bin
good = [s for s in product((0, 1), (0, 2)) if s.count(0) <= 1]
assert Fr(sum(s == (0, 2) for s in good), 3) > Fr(sum(s[0] == 0 for s in good), 3) * Fr(sum(s[1] == 2 for s in good), 3)

# the example with four balls and four bins of capacity one
choices = [(1, 3), (1, 4), (2, 4), (2, 3)]
good = [s for s in product(*choices) if len(set(s)) == 4]
assert sorted(good) == [(1, 4, 2, 3), (3, 1, 4, 2)]
assert all((s[0] == 1) == (s[2] == 2) for s in good)
print("all checks passed:", dict(count))
