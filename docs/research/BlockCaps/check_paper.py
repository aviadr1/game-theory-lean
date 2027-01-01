"""Checks of the statements in paper.tex, in exact rational arithmetic.

Run: python3 check_paper.py            (under a minute, standard library only)

The numbers in the examples are recomputed, and the inequalities are tested on random small
strongly Rayleigh measures: multiaffine products of linear forms in shared variables,
determinantal measures, and their images under external fields. Every comparison is exact.
Nothing here is a proof; the proofs are in the paper and, for upper bounds, also in Lean.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random


# ---------- measures: dict from frozenset to Fraction ----------

def det(M):
    M, d = [list(map(F, r)) for r in M], F(1)
    for c in range(len(M)):
        p = next((r for r in range(c, len(M)) if M[r][c]), None)
        if p is None:
            return F(0)
        if p != c:
            M[c], M[p], d = M[p], M[c], -d
        d *= M[c][c]
        for r in range(c + 1, len(M)):
            f = M[r][c] / M[c][c]
            if f:
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return d


def determinantal(rng, n, d):
    """mu(T) = det(B_T)^2 for a random integer d x n matrix B; homogeneous of degree d."""
    while True:
        B = [[rng.randint(-2, 2) for _ in range(n)] for _ in range(d)]
        mu = {frozenset(T): det([[r[j] for j in T] for r in B]) ** 2
              for T in combinations(range(n), d)}
        mu = {T: v for T, v in mu.items() if v}
        if mu:
            return mu


def linear_forms(rng, n, d):
    """Multiaffine part of a product of d linear forms with nonnegative coefficients.

    This is the multiaffine part of a stable polynomial, hence stable [BBL09, Prop. 4.17]."""
    mu = {frozenset(): F(1)}
    for _ in range(d):
        c0, c = rng.choice([0, 0, 1]), [rng.choice([0, 1, 1, 2, 5]) for _ in range(n)]
        new = {}
        for T, v in mu.items():
            if c0:
                new[T] = new.get(T, 0) + c0 * v
            for i in range(n):
                if i not in T and c[i]:
                    new[T | {i}] = new.get(T | {i}, 0) + c[i] * v
        mu = new
    return mu


def project(mu, keep):
    out = {}
    for T, v in mu.items():
        out[T & keep] = out.get(T & keep, 0) + v
    return out


def field(rng, mu, n):
    lam = [F(rng.randint(1, 6), rng.randint(1, 6)) for _ in range(n)]
    out = {}
    for T, v in mu.items():
        for i in T:
            v = v * lam[i]
        out[T] = v
    return out


def random_sr(rng, n, homogeneous=False):
    d = rng.randint(2, max(2, n - 2))
    kind = rng.randint(0, 2)
    if kind == 0:
        mu = determinantal(rng, n, d)
    elif homogeneous:
        mu = {}
        while not mu:
            mu = {T: v for T, v in linear_forms(rng, n, d).items() if len(T) == d}
    elif kind == 1:
        mu = linear_forms(rng, n, d)
    else:
        mu = project(determinantal(rng, n + 2, d + 1), frozenset(range(n)))
    return field(rng, mu, n) if mu else random_sr(rng, n, homogeneous)


def table(mu, w, e, f):
    m = [[F(0), F(0)], [F(0), F(0)]]
    for T, v in mu.items():
        m[e in T][f in T] += v * w(T)
    return m


def soft(m):
    return m[0][0] * m[1][1] <= m[1][0] * m[0][1]


def blocks(rng, elements, k):
    """k disjoint blocks, and possibly some elements in no block."""
    out = [[] for _ in range(k + 1)]
    for x in elements:
        out[rng.choice([*range(k), *range(k), k])].append(x)
    return [frozenset(b) for b in out[:k]]


def up_sets(m):
    pts, out = list(product((0, 1), repeat=m)), []
    for mask in range(1 << len(pts)):
        A = {p for i, p in enumerate(pts) if mask >> i & 1}
        if all(p[:i] + (1,) + p[i + 1:] in A for p in A for i in range(m)):
            out.append(A)
    return out


UPS = {m: up_sets(m) for m in (1, 2, 3)}


def negatively_associated(mu, elements):
    """All pairs of increasing events of complementary sets of at most three coordinates."""
    Z = sum(mu.values())
    for s in range(1, len(elements)):
        for S in combinations(elements, s):
            T = [i for i in elements if i not in S]
            if len(S) > 3 or len(T) > 3:
                continue
            law = {}
            for U, v in mu.items():
                key = tuple(int(i in U) for i in S), tuple(int(i in U) for i in T)
                law[key] = law.get(key, 0) + v
            for A in UPS[len(S)]:
                for B in UPS[len(T)]:
                    a = sum(v for (x, _), v in law.items() if x in A)
                    b = sum(v for (_, y), v in law.items() if y in B)
                    ab = sum(v for (x, y), v in law.items() if x in A and y in B)
                    if ab * Z > a * b:
                        return False
    return True


# ---------- Section 3 ----------

def check_upper_bounds(rng):
    for _ in range(400):
        n = rng.randint(4, 7)
        mu = random_sr(rng, n)
        k = rng.randint(1, 3)
        R = blocks(rng, range(2, n), k)
        h = [rng.randint(0, len(b)) for b in R]
        assert soft(table(mu, lambda T: all(len(T & b) <= c for b, c in zip(R, h)), 0, 1))
        assert soft(table(mu, lambda T: all(len(T & b) >= c for b, c in zip(R, h)), 0, 1))


def check_negative_association(rng):
    for _ in range(40):
        n = rng.randint(6, 8)
        mu = random_sr(rng, n)
        E = list(range(4))
        R = blocks(rng, range(4, n), 2)
        h = [rng.randint(0, max(0, len(b) - 1)) for b in R]
        nu = project({T: v for T, v in mu.items()
                      if all(len(T & b) <= c for b, c in zip(R, h))}, frozenset(E))
        if nu:
            assert negatively_associated(nu, E)


def check_regression(rng):
    done = 0
    while done < 60:
        n = 7
        mu = random_sr(rng, n)
        A, B, G = frozenset({0, 1, 2}), frozenset({3, 4}), [5, 6]
        h = rng.randint(0, 1)
        for U in UPS[2]:
            means = []
            for c in range(4):
                L = {T: v for T, v in mu.items() if len(T & A) == c and len(T & B) <= h}
                if L:
                    good = sum(v for T, v in L.items() if tuple(int(i in T) for i in G) in U)
                    means.append(good / sum(L.values()))
            assert all(x >= y for x, y in zip(means, means[1:]))
        done += 1


def check_inside_example():
    pts = [(a, b, 1 - b) for a in (0, 1) for b in (0, 1) if a + b <= 1]
    n = len(pts)
    assert n == 3
    assert F(sum(p[0] * p[2] for p in pts), n) == F(1, 3)
    assert F(sum(p[0] for p in pts), n) * F(sum(p[2] for p in pts), n) == F(2, 9)


def check_good_step(rng):
    """The identities (eq:vk) and the value along the path of the Rayleigh lemma."""
    for _ in range(200):
        a, b, c, d = [F(rng.randint(1, 30), rng.randint(1, 9)) for _ in range(4)]
        t = F(rng.randint(0, 9), 9)
        x, y = -t * c / d, -t * b / d
        assert a + b * x + c * y + d * x * y == (a - b * c / d) + b * c / d * (1 - t) ** 2
        n = rng.randint(1, 6)
        v0 = [F(rng.randint(-9, 9)) for _ in range(n + 1)]     # v_k(0)
        def v(k, z):
            return sum(comb(n - k, j) * v0[k + j] * z ** j for j in range(n - k + 1))
        assert v(0, F(1)) == sum(comb(n, k) * v0[k] for k in range(n + 1))
        # v_k' = (n - k) v_{k+1}, coefficient by coefficient
        for k in range(n):
            for j in range(n - k):
                assert (j + 1) * comb(n - k, j + 1) == (n - k) * comb(n - k - 1, j)


# ---------- Section 4 ----------

def four_law():
    w = {}
    for x in product((0, 1), repeat=4):
        k = sum(x[1:])
        w[x] = F([2, 2, 1, 0][k] if x[0] else [0, 1, 3, 5][k])
    return w


def esym(v, k):
    t = F(0)
    for c in combinations(v, k):
        m = F(1)
        for a in c:
            m *= a
        t += m
    return t


def check_four_law(rng):
    for _ in range(500):
        y = [F(rng.randint(-40, 40), rng.randint(1, 9)) for _ in range(3)]
        v = [a + 1 for a in y]
        g, h = esym(y, 2) + 2 * esym(y, 1) + 2, 5 * esym(y, 3) + 3 * esym(y, 2) + esym(y, 1)
        assert g == esym(v, 2) - 1 and h == 5 * esym(v, 3) - 2 * esym(v, 2) + 1
        a, q = v[1] + v[2], v[1] * v[2]
        assert g * (5 * q - 2 * a) - h * a == 5 * q * q - 5 * q + a
        assert 5 * (a * a / 4) ** 2 - 5 * (a * a / 4) + a == a * (5 * a ** 3 - 20 * a + 16) / 16
    assert 16 ** 2 * 27 == 6912 > 6400 == 80 ** 2
    w = four_law()
    assert sum(w.values()) == 28
    assert sum(v for x, v in w.items() if x[0]) == 11

    def mean(f, cond=lambda x: True):
        return sum(f(x) * v for x, v in w.items() if cond(x)) / sum(v for x, v in w.items() if cond(x))
    a, b = (mean(lambda x: sum(x[1:]), lambda x, s=s: x[0] == s) for s in (0, 1))
    assert (a, b, a - b) == (F(36, 17), F(12, 11), F(192, 187))
    assert mean(lambda x: x[0] * sum(x)) - mean(lambda x: x[0]) * mean(sum) == F(-5, 784)
    mu = {frozenset(i for i in range(4) if x[i]): v for x, v in w.items() if v}
    for t in range(12):
        nu = field(rng, mu, 4) if t else mu
        for pins in product((0, 1, None), repeat=4):
            free = [i for i in range(4) if pins[i] is None]
            L = {T: v for T, v in nu.items() if all(p is None or p == (i in T) for i, p in enumerate(pins))}
            if len(free) > 1 and L:
                assert negatively_associated(L, free)


def check_pivot():
    """Lemma 4.2 for m <= 3: the three cases of the proof exhaust all increasing sets."""
    for m in (1, 2, 3):
        for A in UPS[m]:
            if not A or len(A) == 2 ** m:
                continue
            unit = [tuple(int(i == j) for j in range(m)) for i in range(m)]
            co = [tuple(int(i != j) for j in range(m)) for i in range(m)]
            assert (any(u in A for u in unit) or any(c not in A for c in co)
                    or all((2 * sum(p) >= m) if p in A else (2 * sum(p) <= m)
                           for p in product((0, 1), repeat=m)))


# ---------- Section 5 ----------

def random_pf2(rng, n):
    """log-concave with interval support: products of a decreasing ratio sequence."""
    lo = rng.randint(0, 1)
    hi = rng.randint(lo, n)
    ratios = sorted((F(rng.randint(1, 12), rng.randint(1, 6)) for _ in range(hi - lo)), reverse=True)
    w, x = [F(0)] * (n + 2), F(1)
    for i in range(lo, hi + 1):
        w[i] = x
        if i < hi:
            x *= ratios[i - lo]
    assert all(w[i - 1] * w[i + 1] <= w[i] ** 2 for i in range(1, n + 1))
    return w


def check_two_blocks(rng):
    for _ in range(400):
        n = rng.randint(4, 7)
        mu = random_sr(rng, n, homogeneous=True)
        cut = rng.randint(3, n)
        R1, R2 = frozenset(range(2, cut)), frozenset(range(cut, n))
        p, q = random_pf2(rng, n), random_pf2(rng, n)
        assert soft(table(mu, lambda T: p[len(T & R1)] * q[len(T & R2)], 0, 1))
        nu = random_sr(rng, n)                                  # Corollary: one block, any size weight
        plus = R1 | {0, 1}
        assert soft(table(nu, lambda T: p[len(T & R1)] * q[len(T & plus)], 0, 1))


def check_necessity():
    """The two constructions with independent pairs: a gap in the support is detected."""
    for w in ([1, 0, 1], [1, 1, 2, 1], [1, 0, 0, 1]):
        n, found = len(w) - 1, False
        for probs in product((F(0), F(1, 2), F(1)), repeat=n - 2):
            m = [[F(0)] * 2, [F(0)] * 2]
            for x in product((0, 1), repeat=n):
                pr = F(1, 4)
                for xi, p in zip(x[2:], probs):
                    pr *= p if xi else 1 - p
                m[1 - x[0]][1 - x[1]] += pr * w[sum(x)]
            found |= not soft(m)
        assert found


def check_hyperbolic_examples():
    # (z1 + s)^2 (z1 + z2) with the weight (1,1,1,0,...) on z1, for several z2
    for z2 in range(-5, 6):
        z2, h = F(z2), [F(0)] * 3
        for a, c in ((2, (1,)), (1, (0, 2)), (0, (0, 0, 1))):   # (z1+s)^2 = z1^2 + 2 z1 s + s^2
            for s, v in enumerate(c):
                for extra, u in ((1, F(1)), (0, z2)):
                    if a + extra <= 2:
                        h[s] += v * u
        assert h == [z2, 2 * (1 + z2), 1 + z2]
        assert h[1] ** 2 - 4 * h[0] * h[2] == 4 * (1 + z2)
        assert 3 * (1 + z2 ** 2) - 2 * (1 + z2 + z2 ** 2) == (1 - z2) ** 2
    assert all(comb(d + 3, 3) > 2 * d * (d + 1) for d in range(7, 60))
    assert comb(9, 3) <= 2 * 6 * 7


# ---------- Section 6 ----------

def check_mixed(rng):
    for _ in range(600):
        n = rng.randint(4, 7)
        mu = random_sr(rng, n)
        cut = rng.randint(3, n - 1)
        R, B = frozenset(range(2, cut)), frozenset(range(cut, n))
        a, b = (rng.choice([F(0), F(1, 5), F(1, 2), F(1)]) for _ in range(2))
        assert soft(table(mu, lambda T: (1 if T & R else a) * (b if B <= T else 1), 0, 1))
        lo, hi = min(len(T & R) for T in mu), max(len(T & B) for T in mu)
        assert soft(table(mu, lambda T: len(T & R) >= lo + 1 and len(T & B) <= hi - 1, 0, 1))


def check_smaller_root():
    # (r + s)^2 (r + v + 1), terms of positive degree in r, r = 1, s = 1/u, times u^2
    for v, want in ((0, [2, 4, 1]), (1, [3, 6, 1])):
        # u^2 (1 + 1/u)^2 (v + 2) - (v + 1) = coefficients of u^2, u, 1
        assert [(v + 2), 2 * (v + 2), (v + 2) - (v + 1)] == [v + 2, 2 * v + 4, 1] == want
    # roots -1 -+ sqrt(1/2) and -1 -+ sqrt(2/3): the smaller root decreases
    assert F(2, 3) > F(1, 2)


def check_small_sets(rng):
    for _ in range(300):
        n = rng.randint(5, 8)
        mu = {T: v for T, v in linear_forms(rng, n, rng.randint(2, 4)).items()}
        if not mu:
            continue
        R = blocks(rng, range(2, n), rng.randint(1, 3))
        w = []
        for b in R:
            lo = rng.randint(0, 2)
            w.append((lo, rng.randint(lo, 4)))
        assert soft(table(mu, lambda T: all(l <= len(T & b) <= h for b, (l, h) in zip(R, w)), 0, 1))


def five_law():
    mon = {(2, 3): F(1, 3), (1, 2): F(-1), (0, 1): F(1), (0, 2): F(-1, 100), (0, 0): F(-25, 16)}
    c = {}
    for (i, k), v in mon.items():
        for a in range(i + 1):
            for b in range(k + 1):
                c[a, b] = c.get((a, b), 0) + v * comb(i, a) * F(4) ** (i - a) * comb(k, b)
    return c


def check_five_law(rng):
    c = five_law()
    assert [[c[a, b] for b in range(4)] for a in range(3)] == [
        [F(913, 1200), F(449, 50), F(1199, 100), F(16, 3)],
        [F(5, 3), F(6), F(7), F(8, 3)], [F(1, 3), F(1), F(1), F(1, 3)]]
    m00, m10, m11 = (sum(c[a, b] for b in (1, 2, 3)) / (2 if a == 1 else 1) for a in range(3))
    assert (m00, m10, m11) == (F(7891, 300), F(47, 6), F(7, 3))
    assert m00 * m11 == F(55237, 900) > F(55225, 900) == m10 ** 2
    mu = {}
    for x in product((0, 1), repeat=5):
        a, b = x[0] + x[1], sum(x[2:])
        mu[frozenset(i for i in range(5) if x[i])] = c[a, b] / (comb(2, a) * comb(3, b))
    # on the curve x s = 1 + r with x = 50 r^2: F = 25/3 r^2 (2 - 2r - r^2) - 25/16
    for r in (F(1, 7), F(1, 2), F(3, 5), F(2)):
        x = 50 * r * r
        s = (1 + r) / x
        val = x ** 3 * s ** 2 / 3 - x ** 2 * s + x - x ** 2 / 100 - F(25, 16)
        assert val == F(25, 3) * r ** 2 * (2 - 2 * r - r ** 2) - F(25, 16) <= 0
    assert F(25, 3) * F(1, 4) * (2 - 1 - F(1, 4)) == F(25, 16)
    for _ in range(300):                                      # Rayleigh, and so CNA+ (five elements)
        nu = field(rng, mu, 5)
        i, j = rng.sample(range(5), 2)
        assert soft(table(nu, lambda T: 1, i, j))
    for e in range(5):
        for bit in (True, False):
            assert negatively_associated({T: v for T, v in mu.items() if (e in T) == bit},
                                         [i for i in range(5) if i != e])


# ---------- Section 7 ----------

def check_crossing():
    pts = [x for x in product((0, 1), repeat=3) if x[0] + x[1] <= 1 and x[1] + x[2] <= 1]
    n = len(pts)
    assert n == 5
    assert F(sum(x[0] == x[2] == 0 for x in pts), n) == F(2, 5)
    assert F(sum(x[0] == 0 for x in pts), n) * F(sum(x[2] == 0 for x in pts), n) == F(9, 25)


def random_laminar(rng, elements):
    """Two levels: maximal blocks, each with up to two disjoint blocks inside, and intervals."""
    fam = []
    for top in blocks(rng, elements, rng.randint(1, 2)):
        for b in [top, *blocks(rng, sorted(top), 2)]:
            lo = rng.randint(0, min(1, len(b)))
            fam.append((b, lo, rng.randint(lo, len(b))))
    return fam


def check_laminar(rng):
    """The lift with two new pairs reproduces the table of counts; the conjecture on random laws."""
    for _ in range(300):
        n = rng.randint(6, 8)
        mu = random_sr(rng, n)
        fam = random_laminar(rng, range(2, n))

        def ok(T):
            return all(lo <= len(T & b) <= hi for b, lo, hi in fam)
        assert soft(table(mu, ok, 0, 1))
    for _ in range(40):
        mu = random_sr(rng, 6)
        U, V = frozenset({0, 1, 2}), frozenset({3, 4, 5})
        inner = frozenset({0, 1})
        i, j = rng.randint(0, 2), rng.randint(0, 2)
        M = {}
        for T, v in mu.items():
            if len(T & inner) <= 1:
                key = len(T & U), len(T & V)
                M[key] = M.get(key, 0) + v
        lift = {}
        for T, v in mu.items():
            for a, b in product((6, 7), (8, 9)):              # u1, e1 and u2, e2
                lift[T | {a, b}] = v / 4
        t = table(lift, lambda T: len(T & inner) <= 1 and len(T & (U | {6})) == i + 1
                  and len(T & (V | {8})) == j + 1, 7, 9)
        assert t == [[M.get((i + a, j + b), F(0)) / 4 for b in (0, 1)] for a in (0, 1)]


def check_consecutive(rng):
    """The operation on two consecutive terms used to remove a short inner interval."""
    for _ in range(200):
        m = rng.randint(1, 6)
        P = [F(rng.randint(0, 20)) for _ in range(m + 1)]
        a = rng.randint(0, m - 1)

        def diff(p, k):
            for _ in range(k):
                p = [i * c for i, c in enumerate(p)][1:]
            return p

        def rev(p, d):                                        # t^d p(-1/t)
            p = p + [F(0)] * (d + 1 - len(p))
            return [(-1) ** (d - i) * p[d - i] for i in range(d + 1)]
        out = rev(diff(rev(diff(P, a), m - a), m - a - 1), 1)
        want = [(m - a) * P[a], (a + 1) * P[a + 1]]
        assert out[0] * want[1] == out[1] * want[0]
        assert (out == [0, 0]) == (want == [0, 0])


def check_thirteen():
    n, nb = 13, 8
    low = {}
    for b in range(nb + 1):
        for c in range(n - nb + 1):
            if b <= 5 and b + c <= 8:
                key = nb - b, n - nb - c                       # degrees of the complement in t, s
                low[key] = comb(nb, b) * comb(n - nb, c)
    d = min(i + j for i, j in low)
    assert d == 5
    assert {k: v for k, v in low.items() if sum(k) == 5} == {(5, 0): 56, (4, 1): 350, (3, 2): 560}
    assert 25 ** 2 - 4 * 4 * 40 == -15
    for t in range(-6, 7):
        for s in range(-6, 7):
            G = 56 * t ** 5 + 350 * t ** 4 * s + 560 * t ** 3 * s ** 2
            assert G == 14 * t ** 3 * (4 * t * t + 25 * t * s + 40 * s * s)
            dG = 280 * t ** 4 + 1400 * t ** 3 * s + 1680 * t ** 2 * s ** 2
            assert dG == 280 * t ** 2 * (t + 2 * s) * (t + 3 * s)
    t, s = 5, -2
    assert 280 * t ** 2 * (t + 2 * s) * (t + 3 * s) < 0 < 56 * t ** 5 + 350 * t ** 4 * s + 560 * t ** 3 * s ** 2


# ---------- Section 8 ----------

class Gauss:
    """Complex numbers with rational real and imaginary part."""

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(self, o):
        o = o if isinstance(o, Gauss) else Gauss(o)
        return Gauss(self.a + o.a, self.b + o.b)

    def __mul__(self, o):
        o = o if isinstance(o, Gauss) else Gauss(o)
        return Gauss(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a)

    __radd__, __rmul__ = __add__, __mul__

    def __sub__(self, o):
        return self + o * F(-1) if isinstance(o, Gauss) else self + (-o)

    def conj(self):
        return Gauss(self.a, -self.b)

    def norm(self):
        return self.a ** 2 + self.b ** 2


def adj3(M):
    def cof(i, j):
        a, b, c, d = (i + 1) % 3, (i + 2) % 3, (j + 1) % 3, (j + 2) % 3
        return M[a][c] * M[b][d] - M[a][d] * M[b][c]
    return [[cof(j, i) for j in range(3)] for i in range(3)]


def mul3(A, B):
    return [[A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j] for j in range(3)]
            for i in range(3)]


def det3(M):
    A = adj3(M)
    return M[0][0] * A[0][0] + M[0][1] * A[1][0] + M[0][2] * A[2][0]


def forest_step(S, y):
    e = y[0] * y[1] * y[2] + y[0] * y[1] + y[0] * y[2] + y[1] * y[2]
    return [e * S[0], e * S[1] + y[2] * S[0], e * S[2] + y[1] * S[0], e * S[3] + y[0] * S[0],
            e * S[4] + S[0] + (y[0] + y[1]) * S[1] + (y[0] + y[2]) * S[2] + (y[1] + y[2]) * S[3]]


def check_forest_identities(rng):
    def r():
        return F(rng.randint(-9, 9), rng.randint(1, 5))

    def z():
        return Gauss(r(), r())
    for _ in range(300):
        p, t = r(), r()
        q, x0, x1, a, b, c = (z() for _ in range(6))
        M00, M11 = p * p + x0.norm(), q.norm() + t * t + x1.norm()
        M10 = (q * p + x0 * x1.conj()).conj()
        al, be = c * b.conj() - M10, Gauss(p * t) - b * x0.conj() - c * x1.conj()
        assert (M00 + c.norm()) * (M11 + b.norm()) - al.norm() - be.norm() == (
            (b * p + q * c + x0 * t).norm() + (c * t + x1 * p - q.conj() * x0).norm())
        # the transfer identities, multiplied by det U, for C = 1
        P1, P2, P3, S4 = a.norm(), b.norm(), c.norm(), (a * c * b.conj()).a
        u = [r() for _ in range(3)]
        T = forest_step([1 - P1 - P2 - P3 + 2 * S4, P1 - S4, P2 - S4, P3 - S4, S4], [v - 1 for v in u])
        H = [[Gauss(0), a, b], [a.conj(), Gauss(0), c], [b.conj(), c.conj(), Gauss(0)]]
        U = [[H[i][j] + (u[i] if i == j else 0) for j in range(3)] for i in range(3)]
        K = [[H[i][j] + int(i == j) for j in range(3)] for i in range(3)]
        dU, d, A = det3(U), det3(K), adj3(K)
        assert dU.b == d.b == 0
        assert dU.a == sum(T) == u[0] * u[1] * u[2] - u[0] * P3 - u[1] * P2 - u[2] * P1 + 2 * S4
        N = mul3(mul3(A, U), A)
        HN = mul3(H, N)
        assert T[3] + T[4] == N[0][0].a + P3 * dU.a
        assert T[2] + T[4] == N[1][1].a + P2 * dU.a
        assert T[1] + T[4] == N[2][2].a + P1 * dU.a
        assert T[4] == S4 * dU.a - (HN[0][0] + HN[1][1] + HN[2][2]).a / 2 + d.a ** 2


def forests(m):
    """All forests of K_{3,m}, as sets of edges (right vertex, left vertex)."""
    edges = [(j, i) for j in range(m) for i in range(3)]
    for mask in range(1 << len(edges)):
        Fo = [e for k, e in enumerate(edges) if mask >> k & 1]
        root = list(range(3 + m))

        def find(x):
            while root[x] != x:
                x = root[x]
            return x
        for j, i in Fo:
            a, b = find(i), find(3 + j)
            if a == b:
                break
            root[a] = b
        else:
            yield frozenset(Fo), find(0), find(1), find(2)


def check_forest_polynomial(rng):
    """The recursion against all forests, and the invariant on the component, with some y_i < 0."""
    for m in (1, 2, 3):
        y = {(j, i): r for j in range(m) for i in range(3) for r in [F(rng.randint(-9, 9), 7)]}
        S = [F(0)] * 5
        for Fo, a, b, c in forests(m):
            w = F(1)
            for e, v in y.items():
                if e not in Fo:
                    w *= v
            S[4 if a == b == c else 1 if a == b else 2 if a == c else 3 if b == c else 0] += w
        T = [F(1), F(0), F(0), F(0), F(0)]
        for j in range(m):
            T = forest_step(T, [y[j, i] for i in range(3)])
        assert S == T
    tested = negative = 0
    while tested < 400:
        S, neg = [F(1), F(0), F(0), F(0), F(0)], False
        for step in range(rng.randint(1, 5)):
            C, P1 = sum(S), S[1] + S[4]
            u = [F(rng.randint(1, 40), rng.randint(8, 20)) for _ in range(3)]
            new = forest_step(S, [v - 1 for v in u])
            if not (u[0] * u[1] * C > P1 and sum(new) > 0):
                break
            S, neg = new, neg or min(u) < 1
            P = [S[k] + S[4] for k in (1, 2, 3)]
            assert min(P) > 0 and P[0] * P[1] * P[2] >= S[4] ** 2 * sum(S)
            tested, negative = tested + 1, negative + neg
    assert negative > 100


def forest_covariance(m, y):
    w = [y ** 2 * (y + 3) ** 2, 3 * m * y * (y + 3), F(3 * m * (m - 1))]
    diff = 3 * y * ((y + 3) ** 2 * (m + 2 * y + y * y) - m * (m - 1)) / ((y + 3) * sum(w))
    assert diff == ((3 * y + 6) * w[0] + (y + 3) * w[1] - y * w[2]) / ((y + 3) * sum(w))
    pc = m * (y + 3) / (m * (y + 3) + sum(w))
    return diff, pc, pc * (1 - pc) * diff / (3 * m)


def check_pivot_failure():
    for m, y in ((1, F(1)), (2, F(1, 3)), (3, F(1)), (3, F(1, 10))):
        Z = PA = PX = PXA = F(0)
        for Fo, *_ in forests(m):
            v = y ** (3 * m - len(Fo))
            inA = all(sum((j, i) in Fo for i in range(3)) < 3 for j in range(m))
            x = (0, 0) not in Fo
            Z, PA, PX, PXA = Z + v, PA + v * inA, PX + v * x, PXA + v * (x and inA)
        assert PXA / Z - PX / Z * PA / Z == forest_covariance(m, y)[2]
    assert forest_covariance(20, F(1)) == (F(-9, 1396), F(20, 369), F(-1, 181548))
    assert forest_covariance(19, F(1))[2] > 0 and all(48 + 17 * m - m * m < 0 for m in range(20, 200))
    assert forest_covariance(11, F(1, 10))[2] < 0
    for m in range(1, 11):
        assert all(forest_covariance(m, F(k, 50))[2] > 0 for k in range(1, 200))


if __name__ == "__main__":
    rng = Random(194765)
    for name, check in list(globals().items()):
        if name.startswith("check_"):
            check(rng) if check.__code__.co_argcount else check()
            print("ok ", name[6:].replace("_", " "))
    print("all checks passed")
