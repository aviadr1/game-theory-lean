"""Exact checks of the numbered statements of paper.tex on small random instances.

Everything is computed with integers or fractions. Each check enumerates all
assignments (and, for the slot statements, all slot configurations) of a small
model with nonidentical balls, zero probabilities and random admissible tilts.
A failed inequality raises AssertionError with the offending instance.

Run:  python3 check_paper.py            (a few seconds)
"""
from fractions import Fraction as Fr
from itertools import product
from math import comb, prod
from random import Random


# ---------------------------------------------------------------- the model

def admissible(rng, m):
    """A random log-concave sequence on 0..m with interval support."""
    lo = rng.randrange(m + 1)
    hi = rng.randrange(lo, m + 1)
    if rng.random() < 0.3:
        lo, hi = 0, m
    ratios = sorted((Fr(rng.randint(1, 6), rng.randint(1, 6)) for _ in range(hi - lo)),
                    reverse=True)
    w = [Fr(0)] * (m + 2)
    w[lo] = Fr(rng.randint(1, 3))
    for k, r in zip(range(lo, hi), ratios):
        w[k + 1] = w[k] * r
    return w


def is_ordered(w):
    return all(w[i] * w[j + 1] <= w[i + 1] * w[j]
               for j in range(len(w) - 1) for i in range(j + 1))


def model(rng, m, n):
    p = [[rng.choice([0, 0, 1, 1, 2, 5]) for _ in range(n)] for _ in range(m)]
    for row in p:
        if not any(row):
            row[rng.randrange(n)] = 1
    return p, [admissible(rng, m) for _ in range(n)]


def counts(sigma, n):
    b = [0] * n
    for j in sigma:
        b[j] += 1
    return tuple(b)


def count_law(p, w):
    """The weight mu_w pushed forward to count vectors: {k: mu_w(B = k)}."""
    m, n = len(p), len(p[0])
    law = {}
    for sigma in product(range(n), repeat=m):
        b = counts(sigma, n)
        mass = prod(p[e][sigma[e]] for e in range(m)) * prod(w[j][b[j]] for j in range(n))
        if mass:
            law[b] = law.get(b, 0) + mass
    return law


def C(law, f, g):
    """|a| a[fg] - a[f] a[g] for a weight given as a dict."""
    tot = sum(law.values())
    return (tot * sum(x * f(k) * g(k) for k, x in law.items())
            - sum(x * f(k) for k, x in law.items()) * sum(x * g(k) for k, x in law.items()))


def increasing(rng, coords, top):
    """A random nondecreasing function depending only on the given coordinates."""
    parts = []
    for _ in range(rng.randint(1, 3)):
        corner = {j: rng.randrange(top + 2) for j in coords}
        parts.append((rng.randint(1, 4), corner))
    return lambda k: sum(c for c, corner in parts if all(k[j] >= v for j, v in corner.items()))


# ------------------------------------------------------------------ checks

def check_sequences(rng, stats):
    """Lemma 2.4 (cross-multiplied form), Lemma 2.5 and Lemma 4.2."""
    for _ in range(300):
        m = rng.randint(1, 7)
        w, v = admissible(rng, m), admissible(rng, m)
        assert is_ordered(w)
        assert is_ordered([a * b for a, b in zip(w, v)])
        assert is_ordered([w[k] + w[k + 1] for k in range(m + 1)] + [0])
        c = rng.randint(-2, m + 2)
        assert is_ordered([max(k - c, 0) for k in range(m + 2)])
        assert is_ordered([max(c - k, 0) for k in range(m + 2)])
        h = rng.randrange(m + 1)
        D = rng.randrange(m + 1 - h)
        g = [w[h + l] * w[h + D - l] for l in range(D // 2 + 1)]
        delta = [g[0]] + [g[l] - g[l - 1] for l in range(1, D // 2 + 1)]
        assert all(d >= 0 for d in delta)
        for a in range(D + 1):
            assert w[h + a] * w[h + D - a] == sum(
                d for l, d in enumerate(delta) if l <= a and l <= D - a)
        stats["sequence lemmas"] += 1


def check_orientations(rng, stats):
    """Lemma 4.1 (Kahn-Neiman, Lemma 8) on random loopless multigraphs."""
    for _ in range(60):
        nv = rng.randint(2, 4)
        edges = [tuple(rng.sample(range(nv), 2)) for _ in range(rng.randint(1, 6))]
        degs = []
        for bits in product((0, 1), repeat=len(edges)):
            out, inn = [0] * nv, [0] * nv
            for (x, y), bit in zip(edges, bits):
                tail, head = (x, y) if bit else (y, x)
                out[tail] += 1
                inn[head] += 1
            degs.append((out, inn))

        def N(a, b):
            return sum(all(o[z] >= a[z] and i[z] >= b[z] for z in range(nv)) for o, i in degs)

        for _ in range(60):
            a = [rng.randint(0, 3) for _ in range(nv)]
            b = [rng.randint(0, 3) for _ in range(nv)]
            r = [rng.randint(0, a[z]) for z in range(nv)]
            s = [rng.randint(0, min(a[z], a[z] + b[z] - r[z])) for z in range(nv)]
            assert N(a, b) <= N(r, s), (edges, a, b, r, s)
            stats["orientation comparisons"] += 1


def check_counts(rng, stats):
    """The theorems of the introduction for the count vector, by enumeration."""
    for case in range(140):
        m, n = rng.randint(1, 4), rng.randint(2, 3)
        if case % 7 == 0:
            m, n = 4, 4
        p, w = model(rng, m, n)
        law = count_law(p, w)
        rng_m = range(m + 1)

        for u in range(n):
            marg = [sum(x for k, x in law.items() if k[u] == i) for i in rng_m]
            q = [Fr(marg[i], comb(m, i)) for i in rng_m] + [Fr(0)]
            assert is_ordered(q), ("ULC", p, w, u)            # Theorem (ULC)
            stats["ULC marginals"] += 1
            for v in range(n):
                if v == u:
                    continue
                M = [[sum(x for k, x in law.items() if k[u] == i and k[v] == j)
                      for j in rng_m] for i in rng_m]
                for i in rng_m:
                    for k in range(i + 1):
                        for j in rng_m:
                            for l in range(j + 1):                # Theorem (two urns)
                                assert M[i][j] * M[k][l] <= M[i][l] * M[k][j], (p, w, u, v)
                                stats["two-urn minors"] += 1
            others = [j for j in range(n) if j != u]
            for _ in range(3):                                    # Theorem (monotonicity)
                f = increasing(rng, others, m)
                tot = [marg[i] for i in rng_m]
                mom = [sum(x * f(k) for k, x in law.items() if k[u] == i) for i in rng_m]
                for kk in rng_m:
                    for ll in range(kk + 1):
                        assert tot[ll] * mom[kk] <= tot[kk] * mom[ll], (p, w, u)
                        stats["slice comparisons"] += 1

        for _ in range(6):                                        # Theorem (tilted), (a)
            order = rng.sample(range(n), n)
            cut = rng.randrange(1, n)
            f, g = increasing(rng, order[:cut], m), increasing(rng, order[cut:], m)
            assert C(law, f, g) <= 0, ("NA", p, w)
            stats["NA tests"] += 1

        for _ in range(6):                                        # Theorem (tilted), (b)
            phi = []
            for _j in range(n):
                cuts = sorted(rng.sample(range(1, m + 1), rng.randint(0, min(2, m))))
                phi.append([sum(c <= k for c in cuts) for k in rng_m])
            report = lambda k: tuple(phi[j][k[j]] for j in range(n))
            order = rng.sample(range(n), n)
            fixed = order[:rng.randrange(n - 1)]
            rest = order[len(fixed):]
            cut = rng.randrange(1, len(rest))
            f, g = increasing(rng, rest[:cut], 2), increasing(rng, rest[cut:], 2)
            cells = {}
            for k, x in law.items():
                r = report(k)
                cell = cells.setdefault(tuple(r[j] for j in fixed), {})
                cell[r] = cell.get(r, 0) + x
            for cell in cells.values():
                assert C(cell, f, g) <= 0, ("CNA", p, w, phi, fixed)
                stats["CNA tests"] += 1


def check_slots(rng, stats):
    """Section 7: the slot weight, Lemma (pinning is tilting), pairwise and full CNA."""
    for case in range(12):
        m, n = (3, 2) if case % 3 else (2, 3)
        p, w = model(rng, m, n)
        law = count_law(p, w)
        slots = [(j, t) for j in range(n) for t in range(m)]
        Y = list(product((0, 1), repeat=len(slots)))
        size = lambda y: tuple(sum(y[j * m:(j + 1) * m]) for j in range(n))
        nu = {y: Fr(law.get(size(y), 0), prod(comb(m, c) for c in size(y))) for y in Y}
        assert sum(nu.values()) == sum(law.values())

        for _ in range(250):
            pins = {i: rng.randint(0, 1) for i in range(len(slots)) if rng.random() < 0.4}
            a = [sum(v for i, v in pins.items() if slots[i][0] == j) for j in range(n)]
            d = [sum(1 - v for i, v in pins.items() if slots[i][0] == j) for j in range(n)]
            F = [m - a[j] - d[j] for j in range(n)]
            ff = lambda x, r: prod(x - c for c in range(r))
            w_eta = [[w[j][s] * ff(s, a[j]) * ff(m - s, d[j]) if s <= m else Fr(0)
                      for s in range(m + 2)] for j in range(n)]
            assert all(is_ordered(seq) for seq in w_eta)
            law_eta = count_law(p, w_eta)
            kappa = prod(Fr(prod(range(1, F[j] + 1)), prod(range(1, m + 1))) for j in range(n))
            pinned = {y: x for y, x in nu.items() if all(y[i] == v for i, v in pins.items())}
            for y, x in pinned.items():                           # Lemma (pinning is tilting)
                k = size(y)
                assert x == kappa * Fr(law_eta.get(k, 0),
                                       prod(comb(F[j], k[j] - a[j]) for j in range(n)))
            stats["pinning identities"] += 1
            free = [i for i in range(len(slots)) if i not in pins]
            for x1 in free:                                       # Lemmas (pairs of slots)
                for x2 in free:
                    if x1 < x2:
                        assert C(pinned, lambda y: y[x1], lambda y: y[x2]) <= 0, (p, w, pins)
                        stats["pinned slot pairs"] += 1
            if len(free) >= 2:                                    # Theorem (slots)
                order = rng.sample(free, len(free))
                cut = rng.randrange(1, len(free))
                f, g = increasing(rng, order[:cut], 0), increasing(rng, order[cut:], 0)
                assert C(pinned, f, g) <= 0, ("slot CNA", p, w, pins)
                stats["slot CNA tests"] += 1


def check_necessity(rng, stats):
    """Proposition (admissibility is necessary) and the corollary on external fields."""
    def cov(p, w1, m):
        ones = [1] * (m + 1) + [0]
        law = count_law(p, [w1, ones, ones])
        return C(law, lambda k: int(k[1] >= 1), lambda k: int(k[2] >= 1)), sum(law.values())

    for _ in range(200):
        m = rng.randint(2, 6)
        w = [Fr(rng.randint(0, 4)) for _ in range(m + 1)] + [Fr(0)]
        bad = [k for k in range(1, m) if w[k] ** 2 < w[k - 1] * w[k + 1]]
        if bad:                                   # Case 1: log-concavity fails at k
            k = bad[0]
            p = [[1, 0, 0]] * (k - 1) + [[1, 1, 0], [1, 0, 1]]
            c, tot = cov(p, w, k + 1)
            assert tot > 0 and c == w[k - 1] * w[k + 1] - w[k] ** 2 > 0
            stats["necessity cases"] += 1
            continue
        supp = [k for k in range(m + 1) if w[k] > 0]
        gaps = [(i, k) for i, k in zip(supp, supp[1:]) if k - i >= 2]
        if gaps:                                  # Case 2: an internal zero
            i, k = gaps[0]
            d = k - i
            p = [[1, 0, 0]] * i + [[1, 1, 0]] + [[1, 0, 1]] * (d - 1)
            c, tot = cov(p, w, k)
            assert tot == w[i] + w[k] > 0 and c == w[i] * w[k] > 0
            stats["necessity cases"] += 1
        else:
            assert is_ordered(w)
    for num in range(1, 8):                       # fields W in (0, 1) on occupation indicators
        W = Fr(num, 8)
        c, tot = cov([[1, 1, 0], [1, 0, 1]], [Fr(1), W, W, Fr(0)], 2)
        assert c == W - W * W > 0
    for W in (Fr(0), Fr(1), Fr(3, 2), Fr(5)):
        assert is_ordered([Fr(1)] + [W] * 6)
    stats["necessity cases"] += 7


def tables(m, h):
    """All nonnegative integer matrices with row sums m and column sums h."""
    def rows(total, caps):
        if len(caps) == 1:
            if total <= caps[0]:
                yield (total,)
            return
        for x in range(min(total, caps[0]) + 1):
            for rest in rows(total - x, caps[1:]):
                yield (x,) + rest

    def rec(r, caps):
        if r == len(m):
            if not any(caps):
                yield ()
            return
        for row in rows(m[r], caps):
            for rest in rec(r + 1, tuple(c - x for c, x in zip(caps, row))):
                yield (row,) + rest
    return rec(0, tuple(h))


def check_tables(rng, stats):
    """Corollary (contingency tables): the first row is h - B for a tilted urn model."""
    fact = lambda x: prod(range(1, x + 1))
    done = 0
    while done < 80:
        R, n = rng.randint(2, 3), rng.randint(2, 3)
        m = [rng.randint(1, 3) for _ in range(R)]
        h = [rng.randint(0, 4) for _ in range(n)]
        if sum(m) != sum(h):
            continue
        c = [[Fr(rng.choice([0, 1, 1, 2, 3])) for _ in range(n)] for _ in range(R)]
        row = {}
        for X in tables(m, h):
            x = prod(c[r][j] ** X[r][j] / fact(X[r][j]) for r in range(R) for j in range(n))
            if x:
                row[X[0]] = row.get(X[0], 0) + x
        if not row:
            continue
        done += 1
        p = [c[r] for r in range(1, R) for _ in range(m[r])]
        w = [[c[0][j] ** (h[j] - k) / fact(h[j] - k) if k <= h[j] else Fr(0)
              for k in range(len(p) + 2)] for j in range(n)]
        assert all(is_ordered(seq) for seq in w)
        scale = prod(fact(m[r]) for r in range(1, R))
        urn = {tuple(h[j] - k[j] for j in range(n)): x for k, x in count_law(p, w).items()}
        assert urn == {x: v * scale for x, v in row.items()}, (m, h, c)
        for _ in range(6):
            order = rng.sample(range(n), n)
            cut = rng.randrange(1, n)
            f, g = increasing(rng, order[:cut], 3), increasing(rng, order[cut:], 3)
            j0, lo = rng.randrange(n), rng.randint(0, 2)
            hi = rng.randint(lo, 4)
            cell = {x: v for x, v in row.items() if lo <= x[j0] <= hi}
            assert C(row, f, g) <= 0 and C(cell, f, g) <= 0, (m, h, c)
            stats["contingency table tests"] += 2


def two_urn_ok(law, m, n):
    """(W2) for every restriction of the other urns to intervals."""
    ivs = [(lo, hi) for lo in range(m + 1) for hi in range(lo, m + 1)]
    for u in range(n):
        for v in range(u + 1, n):
            rest = [z for z in range(n) if z not in (u, v)]
            for box in product(ivs, repeat=len(rest)):
                M = {}
                for k, x in law.items():
                    if all(lo <= k[z] <= hi for z, (lo, hi) in zip(rest, box)):
                        M[k[u], k[v]] = M.get((k[u], k[v]), 0) + x
                for (i, j), x in M.items():
                    for (k, l), y in M.items():
                        if k < i and l < j and x * y > M.get((i, l), 0) * M.get((k, j), 0):
                            return False
    return True


def check_criterion(rng, stats):
    """Theorem (criterion) for weights on count vectors which are not urn weights.

    The class is the set of all restrictions of one weight to boxes of intervals.
    Restricting urns u and v does not affect (W2) for the pair (u, v)."""
    accepted = 0
    while accepted < 40:
        m, n = rng.choice([(2, 3), (3, 3), (2, 4)])
        p, w = model(rng, m, n)
        law = count_law(p, w)
        if len(law) < 3:
            continue
        for k in rng.sample(sorted(law), rng.randint(1, 2)):
            law[k] *= rng.choice([Fr(1, 2), Fr(2, 3), Fr(3, 2), 2])
        if not two_urn_ok(law, m, n):
            continue
        accepted += 1
        for _ in range(12):
            box = []
            for _ in range(n):
                lo = rng.randint(0, m)
                box.append((lo, rng.randint(lo, m)) if rng.random() < 0.5 else (0, m))
            cell = {k: x for k, x in law.items()
                    if all(lo <= y <= hi for y, (lo, hi) in zip(k, box))}
            order = rng.sample(range(n), n)
            cut = rng.randrange(1, n)
            f, g = increasing(rng, order[:cut], m), increasing(rng, order[cut:], m)
            assert C(cell, f, g) <= 0, ("criterion (a)", law, box)
            u = order[0]
            h = increasing(rng, order[1:], m)
            tot = [sum(x for k, x in cell.items() if k[u] == i) for i in range(m + 1)]
            mean = [sum(x * h(k) for k, x in cell.items() if k[u] == i) for i in range(m + 1)]
            for hi in range(m + 1):
                for lo in range(hi):
                    assert tot[lo] * mean[hi] <= tot[hi] * mean[lo], ("criterion (b)", law, box)
            stats["general criterion tests"] += 2


def check_examples(stats):
    """Section 8: the two examples showing what cannot be dropped."""
    w1 = [1, 0, 0, 1, 0]
    assert all(w1[k] ** 2 >= w1[k - 1] * w1[k + 1] for k in range(1, 4)) and not is_ordered(w1)
    law = count_law([[1, 1, 1]] * 3, [w1, [1, 1, 1, 1, 0], [1, 1, 1, 1, 0]])
    tot = sum(law.values())
    both = sum(x for k, x in law.items() if k[1] >= 1 and k[2] >= 1)
    one = sum(x for k, x in law.items() if k[1] >= 1)
    assert (tot, both, one) == (9, 6, 7) and Fr(both, tot) > Fr(one, tot) ** 2
    law = {k: x for k, x in count_law([[1, 0, 1, 0], [0, 1, 0, 1]], [[1, 1, 1, 0]] * 4).items()
           if k[0] + k[1] == 1}
    cov = Fr(C(law, lambda k: k[0], lambda k: k[3]), sum(law.values()) ** 2)
    assert cov == Fr(1, 4)
    stats["examples"] += 2


def check_product_form(rng, stats):
    """Section 9: identical balls give a product law; a nonidentical example does not."""
    from math import factorial
    for _ in range(40):
        m, n = rng.randint(1, 4), rng.randint(2, 3)
        row = [rng.choice([0, 1, 1, 2, 5]) for _ in range(n)]
        if not any(row):
            row[0] = 1
        w = [admissible(rng, m) for _ in range(n)]
        law = count_law([row] * m, w)
        for k in product(range(m + 1), repeat=n):
            if sum(k) == m:
                closed = factorial(m) * prod(Fr(row[j] ** k[j]) * w[j][k[j]] / factorial(k[j])
                                             for j in range(n))
                assert law.get(k, 0) == closed, ("product form", row, w, k)
        # the factor k -> p^k w(k)/k! is admissible
        for j in range(n):
            g = [Fr(row[j] ** k) * w[j][k] / factorial(k) for k in range(m + 1)] + [Fr(0)]
            assert is_ordered(g), ("product factor", row[j], w[j])
        stats["product-form checks"] += 1
    left = [(2, 1, 0), (0, 2, 1), (1, 0, 2)]
    right = [(1, 2, 0), (0, 1, 2), (2, 0, 1)]
    ones = [[1] * 5] * 3
    law = count_law([[1, 2, 4]] * 3, ones)          # identical balls: the relation holds
    assert prod(law[k] for k in left) == prod(law[k] for k in right)
    law = count_law([[1, 2, 0], [0, 1, 2], [2, 0, 1]], ones)   # ball e: urn e w.p. 1/3, urn e+1 w.p. 2/3
    assert sum(law.values()) == 27
    assert [law[k] for k in left] == [2, 2, 2] and [law[k] for k in right] == [4, 4, 4]
    stats["product-form checks"] += 2


def main(seed=20261207):
    rng = Random(seed)
    stats = dict.fromkeys(
        ["sequence lemmas", "orientation comparisons", "ULC marginals", "two-urn minors",
         "slice comparisons", "NA tests", "CNA tests", "pinning identities",
         "pinned slot pairs", "slot CNA tests", "necessity cases",
         "contingency table tests", "general criterion tests", "examples",
         "product-form checks"], 0)
    check_sequences(rng, stats)
    check_orientations(rng, stats)
    check_counts(rng, stats)
    check_slots(rng, stats)
    check_necessity(rng, stats)
    check_tables(rng, stats)
    check_criterion(rng, stats)
    check_examples(stats)
    check_product_form(Random(seed + 1), stats)
    for name, value in stats.items():
        print(f"{value:>9}  {name}")
    print("all checks passed")


if __name__ == "__main__":
    main()
