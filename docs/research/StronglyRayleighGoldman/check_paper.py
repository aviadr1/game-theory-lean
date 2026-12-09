"""Checks of the statements in paper.tex, in exact rational arithmetic.

Run: python3 check_paper.py            (under a minute)

Every numbered statement of the paper that can be tested by computation is tested on random
instances with integer or rational data, and every number in the examples and figures is
recomputed. The only floating-point step is the comparison of roots in Theorem 3.3 (c), (d).
Nothing here is a proof; the proofs are in the paper and in the Lean files it cites.
"""
from fractions import Fraction as F
from itertools import combinations, permutations
from random import Random
import sys


# ---------- exact linear algebra ----------

def det(M):
    M = [list(map(F, r)) for r in M]
    n, d = len(M), F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            for k in range(c, n):
                M[r][k] -= f * M[c][k]
    return d


def inv(M):
    n = len(M)
    A = [list(map(F, r)) + [F(i == j) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                A[r] = [x - A[r][c] * y for x, y in zip(A[r], A[c])]
    return [r[n:] for r in A]


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]


def add(A, B, s=1):
    return [[a + s * b for a, b in zip(r, q)] for r, q in zip(A, B)]


def scal(c, A):
    return [[c * a for a in r] for r in A]


def tr(A):
    return sum(A[i][i] for i in range(len(A)))


def quad(M, x, y):
    return sum(x[i] * M[i][j] * y[j] for i in range(len(x)) for j in range(len(y)))


def gram_det(M, x, y):
    return quad(M, x, x) * quad(M, y, y) - quad(M, x, y) * quad(M, y, x)


def outer(v):
    return [[a * b for b in v] for a in v]


def zero(d):
    return [[0] * d for _ in range(d)]


def identity(d):
    return [[int(i == j) for j in range(d)] for i in range(d)]


def rand_vec(rng, d):
    return [rng.randint(-3, 3) for _ in range(d)]


def rand_psd(rng, d, rank):
    """X^T X for a random integer rank x d matrix X, with the rows of X."""
    X = [rand_vec(rng, d) for _ in range(rank)]
    M = zero(d)
    for row in X:
        M = add(M, outer(row))
    return M, X


def rand_pd(rng, d):
    while True:
        M, _ = rand_psd(rng, d, d + 1)
        if det(M) != 0:
            return M


# ---------- polynomials det(sum_j z_j A_j) ----------

def perm_sign(p):
    s, p = 1, list(p)
    for i in range(len(p)):
        while p[i] != i:
            j = p[i]
            p[i], p[j] = p[j], p[i]
            s = -s
    return s


def det_poly(mats):
    """Coefficients of det(sum_j z_j mats[j]) as a dict: exponent vector -> coefficient."""
    n, d = len(mats), len(mats[0])
    out = {}
    for p in permutations(range(d)):
        poly = {(0,) * n: perm_sign(p)}
        for i in range(d):
            new = {}
            for mono, c in poly.items():
                for j in range(n):
                    a = mats[j][i][p[i]]
                    if a:
                        m = mono[:j] + (mono[j] + 1,) + mono[j + 1:]
                        new[m] = new.get(m, 0) + c * a
            poly = new
        for m, c in poly.items():
            out[m] = out.get(m, 0) + c
    return {m: c for m, c in out.items() if c}


def two_var(A1, A2, M):
    """p[i][j] = coefficient of x^i y^j in det(x A1 + y A2 + M)."""
    d = len(M)
    p = [[F(0)] * (d + 1) for _ in range(d + 1)]
    for (i, j, _), c in det_poly([A1, A2, M]).items():
        p[i][j] += c
    return p


def cutoff_poly(A1, A2, B, E, c):
    pa, pb = two_var(A1, A2, add(B, E)), two_var(A1, A2, B)
    d = len(B)
    return [[pa[i][j] - c * pb[i][j] for j in range(d + 1)] for i in range(d + 1)]


# ---------- Section 6: the lemmas ----------

def check_lemmas(rng, trials=150):
    for _ in range(trials):
        d = rng.randint(1, 4)
        # Lemma 6.5: det(M + xA1 + yA2) up to order (1,1), any A1, A2, invertible M.
        M = rand_pd(rng, d)
        A1 = [rand_vec(rng, d) for _ in range(d)]
        A2 = [rand_vec(rng, d) for _ in range(d)]
        p, Mi = two_var(A1, A2, M), inv(M)
        N1, N2 = mul(Mi, A1), mul(Mi, A2)
        assert p[0][0] == det(M)
        assert p[1][0] == det(M) * tr(N1) and p[0][1] == det(M) * tr(N2)
        if d >= 2:
            assert p[1][1] == det(M) * (tr(N1) * tr(N2) - tr(mul(N1, N2)))
        else:
            assert tr(N1) * tr(N2) - tr(mul(N1, N2)) == 0
        # Lemma 6.6: B^{-1} - A^{-1} = A^{-1}(E + E B^{-1} E)A^{-1}, positive semidefinite.
        B = rand_pd(rng, d)
        E, _ = rand_psd(rng, d, rng.randint(0, d))
        A = add(B, E)
        Ai, Bi = inv(A), inv(B)
        D = add(Bi, Ai, -1)
        assert D == mul(mul(Ai, add(E, mul(mul(E, Bi), E))), Ai)
        x, y = rand_vec(rng, d), rand_vec(rng, d)
        assert quad(D, x, x) >= 0
        # Lemma 6.7: Gram determinants of a positive semidefinite matrix.
        assert gram_det(D, x, y) >= 0 and gram_det(E, x, y) >= 0
        # Lemma 6.8: det(sU - tV) = (s - t)(s det U - t det V) + st det(U - V) for 2 x 2.
        U = [[F(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(2)] for _ in range(2)]
        V = [[F(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(2)] for _ in range(2)]
        s, t = F(rng.randint(-5, 5), 3), F(rng.randint(-5, 5), 2)
        assert det(add(scal(s, U), scal(t, V), -1)) == \
            (s - t) * (s * det(U) - t * det(V)) + s * t * det(add(U, V, -1))
    print("Lemmas 6.5-6.8: ok")


# ---------- Theorems 1.2 and 1.3 ----------

def check_theorems(rng, trials=250):
    strict = 0
    for _ in range(trials):
        d = rng.randint(1, 4)
        B = rand_pd(rng, d)
        E, _ = rand_psd(rng, d, rng.randint(0, d))
        A = add(B, E)
        Ai, Bi = inv(A), inv(B)
        dA, dB = det(A), det(B)
        c = F(rng.randint(-6, 9), rng.randint(1, 4))
        W = add(scal(dA, Ai), scal(c * dB, Bi), -1)
        D = add(Bi, Ai, -1)
        x, y = rand_vec(rng, d), rand_vec(rng, d)
        # Theorem 6.2, for every real c.
        lhs = quad(W, x, x) * quad(W, y, y) - (dA - c * dB) * (
            dA * gram_det(Ai, x, y) - c * dB * gram_det(Bi, x, y))
        assert lhs == quad(W, x, y) ** 2 + c * dA * dB * gram_det(D, x, y)
        # Remark 6.11: the trace formula for the gap, any ranks, B positive definite.
        A1, X1 = rand_psd(rng, d, rng.randint(1, d))
        A2, X2 = rand_psd(rng, d, rng.randint(1, d))
        p = cutoff_poly(A1, A2, B, E, c)
        gap = p[1][0] * p[0][1] - p[0][0] * (p[1][1] if d >= 2 else 0)
        DA1, DA2 = mul(D, A1), mul(D, A2)
        formula = tr(mul(mul(W, A1), mul(W, A2))) + c * dA * dB * (
            tr(DA1) * tr(DA2) - tr(mul(DA1, DA2)))
        assert gap == formula
        assert tr(mul(mul(W, A1), mul(W, A2))) >= 0 and tr(DA1) * tr(DA2) - tr(mul(DA1, DA2)) >= 0
        if c >= 0:
            assert gap >= 0
            strict += gap > 0
        # Theorem 6.4: B and E only positive semidefinite (often singular), c >= 0.
        Bs, _ = rand_psd(rng, d, rng.randint(0, d))
        Es, _ = rand_psd(rng, d, rng.randint(0, d))
        cs = abs(c)
        q = cutoff_poly(A1, A2, Bs, Es, cs)
        assert q[0][0] * (q[1][1] if d >= 2 else 0) <= q[1][0] * q[0][1]
        # c in [0, 1]: nonnegative coefficients.
        if cs <= 1:
            assert all(v >= 0 for row in q for v in row)
    assert strict > trials // 4
    print("Theorems 6.2 and 6.4 and Remark 6.11: ok")


# ---------- Theorem 6.1, Corollary 6.3 and Section 6.5: measures ----------

def measure(vectors, C):
    """a_S for f(z) = det(C + sum_e z_e v_e v_e^T): dict frozenset -> coefficient."""
    m = len(vectors)
    law = det_poly([outer(v) for v in vectors] + [C])
    a = {}
    for mono, c in law.items():
        assert all(k <= 1 for k in mono[:m])           # f is multiaffine
        S = frozenset(e for e in range(m) if mono[e])
        a[S] = a.get(S, 0) + c
    assert all(c >= 0 for c in a.values())             # nonnegative coefficients
    return a


def cov_given(a, cond, i, j):
    ev = {S: w for S, w in a.items() if cond(S)}
    Z = sum(ev.values())
    if Z == 0:
        return None
    pi = sum(w for S, w in ev.items() if i in S)
    pj = sum(w for S, w in ev.items() if j in S)
    pij = sum(w for S, w in ev.items() if i in S and j in S)
    return F(pi, Z) * F(pj, Z) - F(pij, Z), Z


def check_measures(rng, trials=120):
    formula_checked = bases_checked = corollary_checked = void_checked = 0
    for _ in range(trials):
        d = rng.randint(1, 3)
        m = rng.randint(3, 6)
        vectors = [rand_vec(rng, d) for _ in range(m)]
        homogeneous = rng.random() < 0.5
        C = zero(d) if homogeneous else rand_psd(rng, d, rng.randint(1, d))[0]
        a = measure(vectors, C)
        if not a:
            continue
        if homogeneous:                                  # Cauchy-Binet: a_S = det(V_S)^2
            for S in combinations(range(m), d):
                assert a.get(frozenset(S), 0) == det([vectors[e] for e in S]) ** 2
            assert all(len(S) == d for S in a)
        i, j = 0, 1
        # Lemma 6.12 and Remark 6.13: weights of {i in S} and {i, j in S}; Cov(1_i, 1_j) = -K_ij^2.
        Fm = [row[:] for row in C]
        for v in vectors:
            Fm = add(Fm, outer(v))
        assert det(Fm) == sum(a.values()) and det(Fm) > 0
        Fi = inv(Fm)
        gap0, Z0 = cov_given(a, lambda S: True, i, j)
        assert gap0 == quad(Fi, vectors[i], vectors[j]) ** 2
        A0 = [row[:] for row in C]
        for e in range(2, m):
            A0 = add(A0, outer(vectors[e]))
        if det(A0) != 0:
            assert det(A0) * quad(inv(A0), vectors[i], vectors[j]) == \
                det(Fm) * quad(Fi, vectors[i], vectors[j])
        assert sum(w for S, w in a.items() if i in S) == det(Fm) * quad(Fi, vectors[i], vectors[i])
        assert sum(w for S, w in a.items() if i in S and j in S) == \
            det(Fm) * gram_det(Fi, vectors[i], vectors[j])
        R = frozenset(rng.sample(range(2, m), rng.randint(1, m - 2)))
        res = cov_given(a, lambda S: S & R, i, j)
        if res is None:
            continue
        gap, Z = res
        assert gap >= 0                                  # Theorem 6.1
        # Corollary 6.3: the formula with F0 = C + sum over e outside R, and F = F0 + E.
        F0 = [row[:] for row in C]
        for e in range(m):
            if e not in R:
                F0 = add(F0, outer(vectors[e]))
        x, y = vectors[i], vectors[j]
        missing = sum(w for S, w in a.items() if not S & R)
        assert det(F0) == missing and Z == det(Fm) - det(F0)
        if det(F0) != 0:
            F0i = inv(F0)
            W0 = add(scal(det(Fm), Fi), scal(det(F0), F0i), -1)
            square0 = quad(W0, x, y) ** 2
            second0 = det(Fm) * det(F0) * gram_det(add(F0i, Fi, -1), x, y)
            assert second0 >= 0 and gap == (square0 + second0) / Z ** 2
            corollary_checked += 1
        else:
            assert gap == quad(Fi, x, y) ** 2            # the conditioning is void
            void_checked += 1
        # Remark 6.14: the coefficient form, with A and B not containing v_i and v_j.
        B = [row[:] for row in C]
        for e in range(2, m):
            if e not in R:
                B = add(B, outer(vectors[e]))
        E = zero(d)
        for r in R:
            E = add(E, outer(vectors[r]))
        p = cutoff_poly(outer(x), outer(y), B, E, 1)
        assert p[1][0] * p[0][1] - p[0][0] * p[1][1] == gap * Z ** 2
        assert p[0][0] + p[1][0] + p[0][1] + p[1][1] == Z
        if det(B) != 0:
            A = add(B, E)
            Ai, Bi = inv(A), inv(B)
            W = add(scal(det(A), Ai), scal(det(B), Bi), -1)
            D = add(Bi, Ai, -1)
            assert gap == (quad(W, x, y) ** 2 + det(A) * det(B) * gram_det(D, x, y)) / Z ** 2
            assert quad(W, x, y) == quad(W0, x, y)       # the two terms agree one by one
            assert det(A) * det(B) * gram_det(D, x, y) == second0
            formula_checked += 1
        # The same after an external field on all elements.
        lam = [F(rng.randint(0, 4), rng.randint(1, 3)) for _ in range(m)]
        tilted = {S: w * prod(lam[e] for e in S) for S, w in a.items()}
        res = cov_given(tilted, lambda S: S & R, i, j)
        assert res is None or res[0] >= 0
        # Remark 6.15: for C = 0, passing to complements gives Goldman's formulation.
        if homogeneous:
            comp = {frozenset(range(m)) - S: w for S, w in a.items()}
            res2 = cov_given(comp, lambda S: not R <= S, i, j)
            assert res2 is not None and res2[0] == gap
            bases_checked += 1
    assert min(formula_checked, bases_checked, corollary_checked, void_checked) > 10, \
        (formula_checked, bases_checked, corollary_checked, void_checked)
    print("Theorem 6.1, Corollary 6.3, Lemma 6.12 and Remarks 6.13-6.15: ok")


def check_goldman(rng, trials=80):
    """Remark 6.15 and the paragraph after Theorem 6.1: the comparison with Goldman's Theorem 1."""
    formula = sets = marginal = squares = 0
    for _ in range(trials):
        # Goldman's formula (I-16), for the complement phi = [m] - S and a set R with |R| = m - d.
        # The kernel of phi is I - K with K_ef = v_e^T F^{-1} v_f, and kappa = P(R inside phi).
        d = rng.randint(2, 3)
        m = d + rng.randint(1, 3)
        vectors = [rand_vec(rng, d) for _ in range(m)]
        a = measure(vectors, zero(d))
        total = sum(a.values())
        if total == 0:
            continue
        Fm = zero(d)
        for v in vectors:
            Fm = add(Fm, outer(v))
        Fi = inv(Fm)
        i, j = 0, 1
        R = frozenset(range(2, 2 + m - d))
        if len(R) + 2 <= m:
            got = cov_given(a, lambda S: S & R, i, j)
            kappa = F(sum(w for S, w in a.items() if not S & R), total)
            if got is not None and 0 < kappa < 1:
                kij = -quad(Fi, vectors[i], vectors[j])
                kii = 1 - quad(Fi, vectors[i], vectors[i])
                kjj = 1 - quad(Fi, vectors[j], vectors[j])
                assert got[0] == (kij ** 2 + kappa * (kii * kjj - kij ** 2)) / (1 - kappa) ** 2
                formula += 1
        # Goldman's (I-17) and (I-18), for any R with 0 < kappa < 1: his square is
        # (Q_ij - det Q[iR, jR])^2 with Q = I - K, and it equals (v_i^T W v_j / det F)^2.
        R = frozenset(rng.sample(range(2, m), rng.randint(1, m - 2)))
        got = cov_given(a, lambda S: S & R, i, j)
        kappa = F(sum(w for S, w in a.items() if not S & R), total)
        if got is not None and 0 < kappa < 1:
            Q = [[(1 if e == g else 0) - quad(Fi, vectors[e], vectors[g]) for g in range(m)]
                 for e in range(m)]
            rows, cols = [i] + sorted(R), [j] + sorted(R)
            root = Q[i][j] - det([[Q[e][g] for g in cols] for e in rows])
            F0 = zero(d)
            for e in range(m):
                if e not in R:
                    F0 = add(F0, outer(vectors[e]))
            W0 = add(scal(det(Fm), Fi), scal(det(F0), inv(F0)), -1)
            assert kappa == det(F0) / det(Fm)
            assert root == -quad(W0, vectors[i], vectors[j]) / det(Fm)
            second = det(Fm) * det(F0) * gram_det(add(inv(F0), Fi, -1), vectors[i], vectors[j])
            assert got[0] * (1 - kappa) ** 2 == root ** 2 + second / det(Fm) ** 2
            squares += 1
        # Goldman's consequence for sets: {S meets A1} and {S meets A2} given {S meets R}.
        elems = list(range(m))
        rng.shuffle(elems)
        cut1 = rng.randint(1, m - 2)
        cut2 = rng.randint(cut1 + 1, m - 1)
        A1, A2, R2 = map(frozenset, (elems[:cut1], elems[cut1:cut2], elems[cut2:]))
        ev = {S: w for S, w in a.items() if S & R2}
        Z = sum(ev.values())
        if Z:
            p1 = sum(w for S, w in ev.items() if S & A1)
            p2 = sum(w for S, w in ev.items() if S & A2)
            p12 = sum(w for S, w in ev.items() if S & A1 and S & A2)
            assert p12 * Z <= p1 * p2
            sets += 1
        # A general matrix C: the measure with data (v, C), C = sum_k w_k w_k^T, is the law of
        # the trace on the old elements of the C = 0 measure of the family (v, w).
        d, m = 2, 3
        vectors = [rand_vec(rng, d) for _ in range(m)]
        extra = [rand_vec(rng, d) for _ in range(rng.randint(1, 2))]
        C = zero(d)
        for w in extra:
            C = add(C, outer(w))
        a = measure(vectors, C)
        big = measure(vectors + extra, zero(d))
        trace = {}
        for S, w in big.items():
            T = frozenset(e for e in S if e < m)
            trace[T] = trace.get(T, 0) + w
        assert {S: w for S, w in a.items() if w} == {S: w for S, w in trace.items() if w}
        marginal += 1
        # Section 6.7: the alternating sum gives the weights of {S meets every R_t}.
        d = rng.randint(2, 3)
        k = rng.randint(2, 3)
        m = 2 + k + rng.randint(0, 2)
        vectors = [rand_vec(rng, d) for _ in range(m)]
        Rs = [frozenset({2 + t}) for t in range(k - 1)] + [frozenset(range(1 + k, 1 + k + rng.randint(1, m - 1 - k)))]
        rest = [e for e in range(2, m) if not any(e in R for R in Rs)]
        B = zero(d)
        for e in rest:
            B = add(B, outer(vectors[e]))
        Es = []
        for R in Rs:
            Et = zero(d)
            for e in R:
                Et = add(Et, outer(vectors[e]))
            Es.append(Et)
        P = [[F(0)] * 2 for _ in range(2)]
        for mask in range(2 ** k):
            Mt = [row[:] for row in B]
            for t in range(k):
                if mask >> t & 1:
                    Mt = add(Mt, Es[t])
            q = two_var(outer(vectors[0]), outer(vectors[1]), Mt)
            sign = (-1) ** (k - bin(mask).count("1"))
            for r in range(2):
                for c in range(2):
                    P[r][c] += sign * q[r][c]
        a = measure(vectors, zero(d))
        for r in range(2):
            for c in range(2):
                assert P[r][c] == sum(w for S, w in a.items() if all(S & R for R in Rs)
                                      and (0 in S) == bool(r) and (1 in S) == bool(c))
    assert formula >= 20 and sets >= 40 and marginal >= 40 and squares >= 20, (formula, sets, marginal, squares)
    print("Remark 6.15, the reduction to C = 0, and two sets in Section 6.7: ok")


def prod(xs):
    out = F(1)
    for x in xs:
        out *= x
    return out


def check_tilt_reduction(rng, trials=60):
    """Remark 6.16: weight 1 - c on the configurations missing R is conditioning one dimension up."""
    for _ in range(trials):
        d = rng.randint(1, 3)
        A1, _ = rand_psd(rng, d, rng.randint(1, d))
        A2, _ = rand_psd(rng, d, rng.randint(1, d))
        B, _ = rand_psd(rng, d, rng.randint(0, d))
        E, _ = rand_psd(rng, d, rng.randint(0, d))
        beta, eps = rng.randint(1, 5), rng.randint(1, 5)
        c = F(beta, beta + eps)
        ext = lambda M, t: [r + [0] for r in M] + [[0] * d + [t]]
        p = cutoff_poly(A1, A2, B, E, c)
        q = cutoff_poly(ext(A1, 0), ext(A2, 0), ext(B, beta), ext(E, eps), 1)
        for i in range(d + 1):
            for j in range(d + 1):
                assert q[i][j] == (beta + eps) * p[i][j]
    print("Remark 6.16: ok")


# ---------- Section 6.6: the examples ----------

class Q3i:
    """Numbers a + b*sqrt(3) + (c + e*sqrt(3))*i with rational a, b, c, e."""
    def __init__(self, a=0, b=0, c=0, e=0):
        self.v = (F(a), F(b), F(c), F(e))

    def __add__(self, o):
        return Q3i(*(x + y for x, y in zip(self.v, o.v)))

    def __sub__(self, o):
        return Q3i(*(x - y for x, y in zip(self.v, o.v)))

    def __mul__(self, o):
        a, b, c, e = self.v
        p, q, r, s = o.v
        re = (a * p + 3 * b * q - c * r - 3 * e * s, a * q + b * p - c * s - e * r)
        im = (a * r + 3 * b * s + c * p + 3 * e * q, a * s + b * r + c * q + e * p)
        return Q3i(*re, *im)

    def cube(self):
        return self * self * self

    def is_zero(self):
        return all(x == 0 for x in self.v)


def check_examples():
    # Proposition 6.17: B = E = I_d, a = e_1, b = e_2 gives gap c * 2^(d-2).
    for d in range(2, 6):
        I = identity(d)
        e1, e2 = [int(k == 0) for k in range(d)], [int(k == 1) for k in range(d)]
        for c in (F(-3), F(-1, 2), F(0), F(1, 3), F(1), F(5)):
            p = cutoff_poly(outer(e1), outer(e2), I, I, c)
            assert p[1][0] * p[0][1] - p[0][0] * p[1][1] == c * 2 ** (d - 2)
            assert (p[0][0], p[1][0], p[1][1]) == (2 ** d - c, 2 ** (d - 1) - c, 2 ** (d - 2) - c)
    # Example 6.18 and Figure 1: three coordinates, a pair of parallel vectors on each.
    e = [[int(k == i) for k in range(3)] for i in range(3)]
    a = measure(e + e, zero(3))                          # elements 0,1,2 and R = {3,4,5}
    assert len(a) == 8 and set(a.values()) == {1}
    R = frozenset({3, 4, 5})
    nu = {}
    for S, w in a.items():
        if S & R:
            nu[S - R] = nu.get(S - R, 0) + w
    assert len(nu) == 7 and set(nu.values()) == {1} and frozenset({0, 1, 2}) not in nu
    for i, j in combinations(range(3), 2):
        gap, Z = cov_given(a, lambda S: S & R, i, j)
        assert (gap, Z) == (F(3, 7) * F(3, 7) - F(1, 7), 7) and gap == F(2, 49)
    # its generating polynomial on the diagonal is 3t^2 + 3t + 1, with a root in the upper half-plane
    t = Q3i(F(-1, 2), 0, 0, F(1, 6))                     # t = -1/2 + (sqrt(3)/6) i
    one = Q3i(1)
    assert ((t + one).cube() - t.cube()).is_zero()
    assert (Q3i(3) * t * t + Q3i(3) * t + one).is_zero()
    # Corollary 6.3 for it: F0 = I, F = 2I, W = 3I; the square vanishes and the second term is 2.
    F0, Fm = identity(3), scal(2, identity(3))
    W = add(scal(det(Fm), inv(Fm)), scal(det(F0), inv(F0)), -1)
    assert W == scal(3, identity(3)) and quad(W, e[0], e[1]) == 0
    assert det(Fm) * det(F0) * gram_det(add(inv(F0), inv(Fm), -1), e[0], e[1]) == 2
    assert det(Fm) - det(F0) == 7
    # nu is determinantal for a kernel which is not symmetric: P(T inside the set) = det K_T
    K = [[F(3, 7), F(1, 7), F(-2, 7)], [F(2, 7), F(3, 7), F(1, 7)], [F(-1, 7), F(2, 7), F(3, 7)]]
    for size in range(1, 4):
        for T in combinations(range(3), size):
            inside = F(sum(w for S, w in nu.items() if set(T) <= S), 7)
            assert inside == det([[K[r][c] for c in T] for r in T])
    # Proposition 6.19: (x + y + z)^3 - (x + y)^3 vanishes at x = y = 1 + i/2, z = x * (-3 + i sqrt 3).
    x = Q3i(1, 0, F(1, 2), 0)
    r = Q3i(-3, 0, 0, 1)
    z = x * r
    assert ((x + x + z).cube() - (x + x).cube()).is_zero()
    assert z.v[2] == F(-3, 2) and z.v[3] == 1           # Im z = sqrt(3) - 3/2 > 0 since 3 > 9/4
    # P(x, y) = Q(x, y, 1) on the diagonal: (2t + 1)^3 - (2t)^3 = 12t^2 + 6t + 1, root -1/4 + (sqrt(3)/12) i
    t = Q3i(F(-1, 4), 0, 0, F(1, 12))
    two_t = Q3i(2) * t
    assert ((two_t + one).cube() - two_t.cube()).is_zero()
    assert (Q3i(12) * t * t + Q3i(6) * t + one).is_zero()
    # and (x+y+z)^3 = det((x+y+z) I_3)
    assert det_poly([identity(3)] * 3)[(1, 1, 1)] == 6
    print("Proposition 6.17, Example 6.18, Proposition 6.19 and Figure 1: ok")


# =====================================================================================
# Sections 1-5 and 7: strongly Rayleigh measures
# =====================================================================================
#
# A measure on the subsets of range(N) is a dict frozenset -> Fraction. The test measures are
# strongly Rayleigh for reasons that are independent of the paper:
#   * determinantal measures with data (v, C) (Lemma 6.10; Borcea-Branden-Liggett, Prop. 3.2);
#   * the multiaffine part of a product of linear forms with nonnegative coefficients
#     (taking the multiaffine part preserves stability);
#   * images of these under external fields, conditioning on an element, and complement.

from itertools import chain, permutations
from math import sqrt


def subsets(xs):
    xs = list(xs)
    return (frozenset(c) for r in range(len(xs) + 1) for c in combinations(xs, r))


def sr_determinantal(rng):
    while True:
        d = rng.choice([2, 3])
        m = rng.choice([5, 6, 7])
        vectors = [rand_vec(rng, d) for _ in range(m)]
        C = rng.choice([zero(d), zero(d), identity(d), rand_psd(rng, d, 1)[0]])
        a = measure(vectors, C)
        if sum(a.values()) > 0:
            return m, {S: F(w) for S, w in a.items()}


def sr_linear_forms(rng):
    N = rng.choice([5, 6, 7])
    poly = {frozenset(): F(1)}
    for _ in range(rng.randint(2, 4)):
        coef = [rng.choice([0, 0, 1, 1, 2, 3]) for _ in range(N)]
        const = rng.choice([0, 0, 1, 2])
        if not any(coef):
            coef[rng.randrange(N)] = 1
        new = {}
        for S, w in poly.items():
            if const:
                new[S] = new.get(S, 0) + w * const
            for i in range(N):
                if coef[i] and i not in S:          # the multiaffine part: drop z_i^2
                    T = S | {i}
                    new[T] = new.get(T, 0) + w * coef[i]
        poly = new
    if not poly:
        return sr_linear_forms(rng)
    return N, poly


def sr_random(rng):
    N, mu = rng.choice([sr_determinantal, sr_linear_forms])(rng)
    if rng.random() < 0.5:                           # external field
        lam = [F(rng.randint(1, 4), rng.randint(1, 3)) for _ in range(N)]
        mu = {S: w * prod(lam[i] for i in S) for S, w in mu.items()}
    if rng.random() < 0.3:                           # complement
        full = frozenset(range(N))
        mu = {full - S: w for S, w in mu.items()}
    if rng.random() < 0.3:                           # condition on an element being absent
        i = rng.randrange(N)
        nu = {S: w for S, w in mu.items() if i not in S}
        if nu:
            mu = nu
    return N, {S: w for S, w in mu.items() if w}


def mass(mu, pred):
    return sum(w for S, w in mu.items() if pred(S))


def random_blocks(rng, N, forbidden, kmax=3):
    """Pairwise disjoint nonempty subsets of range(N) avoiding `forbidden`."""
    free = [i for i in range(N) if i not in forbidden]
    rng.shuffle(free)
    k = rng.randint(1, kmax)
    blocks = []
    for _ in range(k):
        if not free:
            break
        size = rng.randint(1, min(3, len(free)))
        blocks.append(frozenset(free[:size]))
        free = free[size:]
    return blocks


def soft_entries(mu, e, f, blocks, alpha):
    m = {(a, b): F(0) for a in (0, 1) for b in (0, 1)}
    for S, w in mu.items():
        for R, al in zip(blocks, alpha):
            if not (S & R):
                w = w * al
        m[(int(e in S), int(f in S))] += w
    return m


def check_soft(rng, trials=400):
    """Theorem 1.5, and Corollary 3.8 (external fields are part of the random measures)."""
    strict = 0
    for _ in range(trials):
        N, mu = sr_random(rng)
        e, f = rng.sample(range(N), 2)
        blocks = random_blocks(rng, N, {e, f})
        alpha = [rng.choice([F(0), F(0), F(1), F(rng.randint(0, 6), 6)]) for _ in blocks]
        m = soft_entries(mu, e, f, blocks, alpha)
        assert m[0, 0] * m[1, 1] <= m[1, 0] * m[0, 1], (mu, e, f, blocks, alpha)
        strict += m[0, 0] * m[1, 1] > 0
    assert strict > trials // 10
    print("Theorem 1.5 (%d instances, %d with a positive left-hand side): ok" % (trials, strict))


# ---------- Section 2 ----------

def check_rayleigh_real_points(rng, trials=300):
    """Corollary 2.3 at real points, negative coordinates included; Lemma 2.2 is the case n = 2."""
    for _ in range(trials):
        N, mu = sr_random(rng)
        i, j = rng.sample(range(N), 2)
        xi = [F(rng.randint(-6, 6), rng.randint(1, 3)) for _ in range(N)]

        def ev(S_required):
            return sum(w * prod(xi[l] for l in S - S_required)
                       for S, w in mu.items() if S_required <= S)
        P = ev(frozenset())
        Pi, Pj, Pij = ev(frozenset([i])), ev(frozenset([j])), ev(frozenset([i, j]))
        assert Pi * Pj >= P * Pij
    print("Corollary 2.3 at real points: ok")


# ---------- Section 3 ----------

def bilinear(mu, e, f, S):
    """P_S for P = g_mu: coefficients (p00, p10, p01, p11) of the sets inside S + {e, f}."""
    p = [F(0)] * 4
    allowed = S | {e, f}
    for T, w in mu.items():
        if T <= allowed:
            p[int(e in T) + 2 * int(f in T)] += w
    return p


def alt_sum(mu, e, f, blocks, c, J, S):
    """Phi_J(S) of (3.1), computed from the definition."""
    out = [F(0)] * 4
    J = list(J)
    for r in range(len(J) + 1):
        for K in combinations(J, r):
            coef = prod(-c[i] for i in J if i not in K)
            RK = frozenset(chain.from_iterable(blocks[i] for i in K))
            out = [o + coef * p for o, p in zip(out, bilinear(mu, e, f, S | RK))]
    return out


def larger_root(p):
    p00, p10, p01, p11 = (float(x) for x in p)
    b = p10 + p01
    disc = b * b - 4 * p00 * p11
    assert p00 > 0 and disc >= -1e-12
    return (-b + sqrt(max(disc, 0.0))) / (2 * p00)


def shift(mu, N, eps):
    """The measure with generating polynomial g_mu(z + eps)."""
    out = {}
    for T, w in mu.items():
        for U in subsets(T):
            out[U] = out.get(U, 0) + w * eps ** (len(T) - len(U))
    return out


def check_core(rng, trials=120):
    """Lemma 3.1, the recurrence (3.2), and Theorem 3.3 (a)-(d) for generating polynomials
    with positive constant term; also Remark 3.5 (numbers c_i > 1 when the pair is positive).
    Roots are compared in floating point."""
    tol = 1e-7
    beyond = 0
    for _ in range(trials):
        N, mu = sr_random(rng)
        if N > 6:
            continue
        mu = shift(mu, N, F(1, rng.randint(2, 5)))
        e, f = rng.sample(range(N), 2)
        blocks = random_blocks(rng, N, {e, f}, kmax=2)
        k = len(blocks)
        big = rng.random() < 0.4
        c = [F(rng.randint(1, 12), 6) if big else F(rng.randint(0, 5), 6) for _ in blocks]
        V = frozenset(range(N)) - {e, f}
        RI = frozenset(chain.from_iterable(blocks))
        outside = sorted(V - RI)
        B = frozenset(x for x in outside if rng.random() < 0.6)
        I = range(k)

        # Lemma 3.1 for J = I and S = B.
        phi = alt_sum(mu, e, f, blocks, c, I, B)
        direct = [F(0)] * 4
        for T, w in mu.items():
            if T <= B | RI | {e, f}:
                w = w * prod(1 - c[i] for i in I if not (T & blocks[i]))
                direct[int(e in T) + 2 * int(f in T)] += w
        assert phi == direct

        # The recurrence (3.2).
        if k == 2:
            lhs = alt_sum(mu, e, f, blocks, c, [0, 1], B)
            a1 = alt_sum(mu, e, f, blocks, c, [0], B | blocks[1])
            a0 = alt_sum(mu, e, f, blocks, c, [0], B)
            assert lhs == [x - c[1] * y for x, y in zip(a1, a0)]

        def positive(I_, B_):
            for r in range(len(I_) + 1):
                for J in combinations(I_, r):
                    rest = frozenset(chain.from_iterable(blocks[i] for i in I_ if i not in J))
                    for D in subsets(rest):
                        if alt_sum(mu, e, f, blocks, c, J, B_ | D)[0] <= 0:
                            return False
            return True

        if not positive(I, B):
            assert big                                   # positivity is automatic for c < 1
            continue
        beyond += big and any(ci > 1 for ci in c)
        p00, p10, p01, p11 = phi
        assert (p10 + p01) ** 2 >= 4 * p00 * p11         # (a)
        assert p00 * p11 <= p10 * p01                    # (b)
        rho = larger_root(phi)
        for r in range(k + 1):                           # (c)
            for J in combinations(I, r):
                rest = frozenset(chain.from_iterable(blocks[i] for i in I if i not in J))
                for D in subsets(rest):
                    assert larger_root(alt_sum(mu, e, f, blocks, c, J, B | D)) <= rho + tol
        for v in outside:                                # (d)
            if v not in B and positive(I, B | {v}):
                assert rho <= larger_root(alt_sum(mu, e, f, blocks, c, I, B | {v})) + tol
    assert beyond > 0
    print("Lemma 3.1, (3.2), Theorem 3.3 and Remark 3.5 (%d instances with some c_i > 1): ok" % beyond)


def check_counts(rng, trials=150):
    """Theorem 3.6 and Lemma 3.7: all 2 x 2 minors of the count matrix, the covariance identity
    of Step 4, and inequality (3.13) for random nondecreasing functions."""
    for _ in range(trials):
        N, mu = sr_random(rng)
        items = list(range(N))
        rng.shuffle(items)
        a, b = rng.randint(1, 3), rng.randint(1, 2)
        if a + b > N:
            continue
        A, B = frozenset(items[:a]), frozenset(items[a:a + b])
        blocks = random_blocks(rng, N, A | B, kmax=2)
        alpha = [rng.choice([F(0), F(1), F(rng.randint(0, 4), 4)]) for _ in blocks]

        def weight(T):
            return prod(al for R, al in zip(blocks, alpha) if not (T & R))
        M = [[F(0)] * (b + 1) for _ in range(a + 1)]
        for T, w in mu.items():
            M[len(T & A)][len(T & B)] += w * weight(T)
        for i1 in range(a + 1):
            for i2 in range(i1, a + 1):
                for j1 in range(b + 1):
                    for j2 in range(j1, b + 1):
                        assert M[i1][j1] * M[i2][j2] <= M[i1][j2] * M[i2][j1]
        # Step 1: the symmetrization over A has the same matrix and is invariant.
        sym = {}
        Alist = sorted(A)
        for perm in permutations(Alist):
            s = dict(zip(Alist, perm))
            for T, w in mu.items():
                U = frozenset(s.get(x, x) for x in T)
                sym[U] = sym.get(U, 0) + w
        M2 = [[F(0)] * (b + 1) for _ in range(a + 1)]
        for T, w in sym.items():
            M2[len(T & A)][len(T & B)] += w * weight(T)
        nf = prod(F(x) for x in range(1, a + 1))
        assert all(M2[i][j] == nf * M[i][j] for i in range(a + 1) for j in range(b + 1))
        Z = sum(map(sum, M))
        if Z == 0:
            continue
        f = sorted(F(rng.randint(-3, 3)) for _ in range(a + 1))
        g = sorted(F(rng.randint(-3, 3)) for _ in range(b + 1))
        Efg = sum(M[i][j] * f[i] * g[j] for i in range(a + 1) for j in range(b + 1))
        Ef = sum(M[i][j] * f[i] for i in range(a + 1) for j in range(b + 1))
        Eg = sum(M[i][j] * g[j] for i in range(a + 1) for j in range(b + 1))
        cov = Z * Efg - Ef * Eg                          # Z^2 Cov
        ident = sum((f[i2] - f[i1]) * (g[j2] - g[j1]) * (M[i1][j1] * M[i2][j2] - M[i1][j2] * M[i2][j1])
                    for i1 in range(a + 1) for i2 in range(i1 + 1, a + 1)
                    for j1 in range(b + 1) for j2 in range(j1 + 1, b + 1))
        assert cov == ident and cov <= 0
    print("Theorem 3.6 and Lemma 3.7: ok")


# ---------- Section 4 ----------

def random_family(rng, N, kmax=3):
    """Pairwise disjoint nonempty sets A, B and a family F, all disjoint."""
    items = list(range(N))
    rng.shuffle(items)
    sets = []
    while items and len(sets) < kmax + 2:
        size = rng.randint(1, min(2, len(items)))
        sets.append(frozenset(items[:size]))
        items = items[size:]
    return sets


def M_of(mu, fam):
    return mass(mu, lambda T: all(not (C <= T) for C in fam))


def generated(fam):
    return lambda T: any(C <= T for C in fam)


def occur_disjointly(predA, predB, T):
    """The definition: T contains disjoint sets L in A and M in B."""
    T = list(T)
    for L in subsets(T):
        if predA(L):
            for Mset in subsets(set(T) - L):
                if predB(Mset):
                    return True
    return False


def check_sets_and_bk(rng, trials=250):
    nontrivial = 0
    for _ in range(trials):
        N, mu = sr_random(rng)
        sets = random_family(rng, N)
        if len(sets) < 3:
            continue
        A, B, fam = sets[0], sets[1], sets[2:]
        fam = fam[:rng.randint(0, len(fam))]
        avoid = lambda T: all(not (C <= T) for C in fam)
        mAB = mass(mu, lambda T: A <= T and B <= T and avoid(T))
        mA = mass(mu, lambda T: A <= T and avoid(T))
        mB = mass(mu, lambda T: B <= T and avoid(T))
        assert mAB * M_of(mu, fam) <= mA * mB                               # (4.1)
        assert M_of(mu, fam + [A, B]) * M_of(mu, fam) <= M_of(mu, fam + [A]) * M_of(mu, fam + [B])   # (4.2)
        nontrivial += mAB > 0 and len(fam) >= 2

        # Corollary 4.2 and Lemma 4.3.
        sets2 = random_family(rng, N, kmax=4)
        Bset, rest = sets2[0], sets2[1:]
        cut = rng.randint(0, len(rest))
        Ffam, Gfam = rest[:cut], rest[cut:]
        assert (M_of(mu, Ffam + Gfam + [Bset]) * M_of(mu, Ffam)
                <= M_of(mu, Ffam + Gfam) * M_of(mu, Ffam + [Bset]))
        if Gfam:
            m_ = len(Gfam)
            lhs = M_of(mu, Gfam + Ffam) ** (m_ - 1) * M_of(mu, Ffam)
            rhs = prod(M_of(mu, [C for C in Gfam if C != Ci] + Ffam) for Ci in Gfam)
            assert lhs <= rhs

        # Theorem 1.4, with the disjoint occurrence computed from its definition.
        if N <= 6:
            fam_all = random_family(rng, N, kmax=4)
            nD = rng.randint(0, 1)
            Dfam, S = fam_all[:nD], fam_all[nD:]
            S1 = [C for C in S if rng.random() < 0.6]
            S2 = [C for C in S if rng.random() < 0.6]
            gA, gB = generated(S1), generated(S2)
            avoidD = lambda T: all(not (C <= T) for C in Dfam)
            circ = lambda T: occur_disjointly(gA, gB, T)
            two = lambda T: any(C <= T and C2 <= T and C != C2 for C in S1 for C2 in S2)
            for T in mu:
                assert circ(T) == two(T)
            lhs = mass(mu, lambda T: circ(T) and avoidD(T)) * mass(mu, avoidD)
            rhs = mass(mu, lambda T: gA(T) and avoidD(T)) * mass(mu, lambda T: gB(T) and avoidD(T))
            assert lhs <= rhs, (mu, S1, S2, Dfam)
    assert nontrivial > 10
    print("Proposition 4.1, Corollary 4.2, Lemma 4.3 and Theorem 1.4: ok")


# ---------- Section 5 ----------

def sqrt_gap_le(r0, r1, X):
    """(sqrt r0 - sqrt r1)^2 <= X, decided exactly for nonnegative rationals r0, r1."""
    t = r0 + r1 - X
    return t <= 0 or t * t <= 4 * r0 * r1


def check_three(rng, trials=300):
    sharp = 0
    for _ in range(trials):
        N, mu = sr_random(rng)
        e, f, g = rng.sample(range(N), 3)
        others = [i for i in range(N) if i not in (e, f)]
        R = frozenset(rng.sample(others, rng.randint(1, min(3, len(others)))))
        Z1 = sum(mu.values())
        Z0 = mass(mu, lambda T: not (T & R))
        a1, u1 = Z1, mass(mu, lambda T: e in T)
        v1, w1 = mass(mu, lambda T: f in T), mass(mu, lambda T: e in T and f in T)
        a0 = Z0
        u0 = mass(mu, lambda T: e in T and not (T & R))
        v0 = mass(mu, lambda T: f in T and not (T & R))
        w0 = mass(mu, lambda T: e in T and f in T and not (T & R))
        d1, d0 = u1 * v1 - a1 * w1, u0 * v0 - a0 * w0
        mm = u0 * v1 + u1 * v0 - a0 * w1 - a1 * w0
        if Z0 > 0:
            # Theorem 5.1.
            pe, pf, pe0, pf0 = u1 / a1, v1 / a1, u0 / a0, v0 / a0
            r, r0 = pe * pf - w1 / a1, pe0 * pf0 - w0 / a0
            assert r >= 0 and r0 >= 0 and pe0 >= pe and pf0 >= pf
            X = (pe0 - pe) * (pf0 - pf)
            assert sqrt_gap_le(r0, r, X)
            assert mm == a0 * a1 * (r + r0 - X)
            if len(R) == 1:                              # the upper bound for one element
                t = X - r0 - r
                assert t <= 0 or t * t <= 4 * r0 * r
        # Corollary 5.2: alpha <= 1, any sign; for one element every real alpha.
        for _ in range(4):
            alpha = F(rng.randint(-12, 3), 3)
            if len(R) == 1 and rng.random() < 0.5:
                alpha = F(rng.randint(-12, 12), 3)
            m = soft_entries(mu, e, f, [R], [alpha])
            assert m[0, 0] * m[1, 1] <= m[1, 0] * m[0, 1]
            c = 1 - alpha
            assert m[1, 0] * m[0, 1] - m[0, 0] * m[1, 1] == d1 - c * mm + c * c * d0

        # Theorem 5.4 and the computation after it, for the normalized measure.
        P = {T: w / Z1 for T, w in mu.items()}
        p = lambda *els: mass(P, lambda T: all(x in T for x in els))
        pe, pf, pg = p(e), p(f), p(g)
        al, be, ga = pe * pf - p(e, f), pe * pg - p(e, g), pf * pg - p(f, g)
        kappa = sum(w * (int(e in T) - pe) * (int(f in T) - pf) * (int(g in T) - pg)
                    for T, w in P.items())
        assert kappa == p(e, f, g) - pe * p(f, g) - pf * p(e, g) - pg * p(e, f) + 2 * pe * pf * pg
        dd0 = al
        dd1 = pe * p(f, g) + pf * p(e, g) - p(e, f, g) - pg * p(e, f)
        dd2 = p(e, g) * p(f, g) - pg * p(e, f, g)
        assert dd1 == 2 * pg * al - kappa and dd2 == be * ga - pg * kappa + pg * pg * al
        assert dd1 * dd1 - 4 * dd0 * dd2 == kappa * kappa - 4 * al * be * ga
        assert al >= 0 and be >= 0 and ga >= 0
        assert kappa * kappa <= 4 * al * be * ga
        sharp += kappa != 0 and kappa * kappa == 4 * al * be * ga

        # Corollary 5.5.
        cs = {i: F(rng.randint(0, 4)) for i in range(N) if i not in (e, f)}
        L = lambda T: sum(cs[i] for i in T if i in cs)
        EL = sum(w * L(T) for T, w in P.items())
        covE = sum(w * (int(e in T) - pe) * (L(T) - EL) for T, w in P.items())
        covF = sum(w * (int(f in T) - pf) * (L(T) - EL) for T, w in P.items())
        k3 = sum(w * (int(e in T) - pe) * (int(f in T) - pf) * (L(T) - EL) for T, w in P.items())
        assert covE <= 0 and covF <= 0
        assert k3 * k3 <= 4 * al * (-covE) * (-covF)
    print("Theorem 5.1, Corollaries 5.2 and 5.5, Theorem 5.4 (equality in %d instances): ok" % sharp)


def check_kappa_determinantal(rng, trials=100):
    """Remark 5.6. Real case: a determinantal measure with C = 0 has K = V^T (V V^T)^{-1} V,
    Cov = -K_ef^2 and kappa_3 = 2 K_ef K_fg K_ge, so Theorem 5.4 is an equality. Complex case:
    the algebraic identity kappa_3 = 2 Re(K_ef K_fg K_ge) for a Hermitian 3 x 3 matrix, where
    inclusion probabilities are principal minors."""
    done = 0
    while done < trials:
        d, m = rng.choice([(2, 5), (3, 5), (3, 6)])
        vectors = [rand_vec(rng, d) for _ in range(m)]
        Fm = zero(d)
        for v in vectors:
            Fm = add(Fm, outer(v))
        if det(Fm) == 0:
            continue
        done += 1
        Fi = inv(Fm)
        K = [[quad(Fi, vectors[i], vectors[j]) for j in range(m)] for i in range(m)]
        a = measure(vectors, zero(d))
        Z = sum(a.values())
        P = {T: F(w) / Z for T, w in a.items()}
        p = lambda *els: mass(P, lambda T: all(x in T for x in els))
        e, f, g = rng.sample(range(m), 3)
        assert p(e) == K[e][e] and p(e, f) - p(e) * p(f) == -K[e][f] ** 2
        assert p(e, f, g) == det([[K[x][y] for y in (e, f, g)] for x in (e, f, g)])
        kappa = sum(w * (int(e in T) - p(e)) * (int(f in T) - p(f)) * (int(g in T) - p(g))
                    for T, w in P.items())
        assert kappa == 2 * K[e][f] * K[f][g] * K[g][e]
        assert kappa ** 2 == 4 * K[e][f] ** 2 * K[e][g] ** 2 * K[f][g] ** 2
    for _ in range(trials):
        # Hermitian K with Gaussian rational entries: pairs (re, im).
        q = lambda: F(rng.randint(-5, 5), rng.randint(1, 4))
        k11, k22, k33 = q(), q(), q()
        a, b, c = (q(), q()), (q(), q()), (q(), q())     # K12, K23, K31
        cmul = lambda x, y: (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
        n2 = lambda x: x[0] ** 2 + x[1] ** 2
        triple = cmul(cmul(a, b), c)                     # K12 K23 K31
        det3 = k11 * k22 * k33 - k11 * n2(b) - k22 * n2(c) - k33 * n2(a) + 2 * triple[0]
        p12, p23, p13 = k11 * k22 - n2(a), k22 * k33 - n2(b), k11 * k33 - n2(c)
        kappa = det3 - k11 * p23 - k22 * p13 - k33 * p12 + 2 * k11 * k22 * k33
        assert kappa == 2 * triple[0]
        assert kappa ** 2 <= 4 * n2(a) * n2(b) * n2(c)
        assert (kappa ** 2 == 4 * n2(a) * n2(b) * n2(c)) == (triple[1] == 0)
    print("Remark 5.6: ok")


# ---------- Corollary 6.20 and Section 7 ----------

def check_detk(rng, trials=40):
    """Corollary 6.20 for k = 2, 3, matrices of rank up to two, and numbers c_t in [0, 1]."""
    for _ in range(trials):
        d = rng.choice([2, 3])
        k = rng.choice([2, 3])
        A1, A2 = rand_psd(rng, d, rng.randint(1, 2))[0], rand_psd(rng, d, rng.randint(1, 2))[0]
        B = rng.choice([zero(d), rand_psd(rng, d, 1)[0], identity(d)])
        Es = [rand_psd(rng, d, rng.randint(1, 2))[0] for _ in range(k)]
        cs = [rng.choice([F(1), F(1), F(rng.randint(0, 4), 4)]) for _ in range(k)]
        p = [[F(0), F(0)], [F(0), F(0)]]
        for r in range(k + 1):
            for T in combinations(range(k), r):
                M = B
                for t in T:
                    M = add(M, Es[t])
                coef = prod(-cs[t] for t in range(k) if t not in T)
                q = two_var(A1, A2, M)
                for i in (0, 1):
                    for j in (0, 1):
                        p[i][j] += coef * q[i][j]
        assert p[0][0] * p[1][1] <= p[1][0] * p[0][1]
    print("Corollary 6.20: ok")


def check_section7():
    # Polya frequency sequences of order two.
    def pf2(w):
        n = len(w)
        return all(x >= 0 for x in w) and all(
            w[i] * w[j + m] <= w[i + m] * w[j]
            for i in range(n) for j in range(i, n) for m in range(n - j))
    for num in range(-4, 9):
        al = F(num, 4)
        assert pf2([al] + [F(1)] * 6) == (0 <= al <= 1)
    for lo in range(5):
        for hi in range(lo, 6):
            assert pf2([F(int(lo <= j <= hi)) for j in range(7)])
    # Example 5.3: negative weights fail for two sets.
    pairs = [(0, 4), (1, 5), (2, 3)]
    mu = {frozenset([a, b, x]): F(1) for a in pairs[0] for b in pairs[1] for x in pairs[2]}
    assert len(mu) == 8
    m = soft_entries(mu, 0, 1, [frozenset([2]), frozenset([3, 4, 5])], [F(-2), F(-1)])
    assert (m[1, 1], m[1, 0], m[0, 1], m[0, 0]) == (-3, -1, -1, -1)
    assert m[0, 0] * m[1, 1] == 3 > 1 == m[1, 0] * m[0, 1]
    # Example 7.3.
    sets = [frozenset(s) for s in ({0, 1}, {0, 2}, {3, 1}, {3, 2})]
    R = {2, 3}
    cond = [s for s in sets if s & R]
    assert len(cond) == 3
    p0 = F(sum(0 in s for s in cond), 3)
    p2 = F(sum(2 in s for s in cond), 3)
    p02 = F(sum(0 in s and 2 in s for s in cond), 3)
    assert (p0, p2, p02) == (F(1, 3), F(2, 3), F(1, 3)) and p02 > p0 * p2 == F(2, 9)
    # Example 7.4: binomial coefficients 1 4 6 4 1; 2 + 3t + 2t^2 and t^2 + 2t + 2 have no real root.
    from math import comb
    assert [comb(4, j) for j in range(5)] == [1, 4, 6, 4, 1]
    assert 3 * 3 - 4 * 2 * 2 < 0 and 2 * 2 - 4 * 2 < 0
    # (1 + t)^4 - 1 = t (t + 2)(t^2 + 2t + 2)
    for t in range(-5, 6):
        assert (1 + t) ** 4 - 1 == t * (t + 2) * (t * t + 2 * t + 2)
        assert 4 * t + 6 * t ** 2 + 4 * t ** 3 == 2 * t * (2 + 3 * t + 2 * t * t)
    print("Example 5.3 and Section 7: ok")


def check_twovalues(rng, trials=300):
    """Proposition 7.2: weights supported on two consecutive values keep the strongly Rayleigh
    property. Tested with Branden's criterion (BBL09, Theorem 4.1): the Rayleigh difference of
    the multiaffine generating polynomial is nonnegative at every real point."""
    tested = 0
    for _ in range(trials):
        N, mu = sr_random(rng)
        blocks = random_blocks(rng, N, frozenset(), kmax=2)
        R = frozenset().union(*blocks)
        rest = [v for v in range(N) if v not in R]
        if len(rest) < 2:
            continue
        ws = []
        for Rb in blocks:
            l = rng.randint(0, len(Rb))
            w = {l: F(rng.randint(0, 4), rng.randint(1, 3)), l + 1: F(rng.randint(0, 4), rng.randint(1, 3))}
            ws.append(w)
        nu = {}
        for T, m in mu.items():
            wt = prod(w.get(len(T & Rb), F(0)) for Rb, w in zip(blocks, ws))
            if wt:
                U = T - R
                nu[U] = nu.get(U, F(0)) + m * wt
        if not any(nu.values()):
            continue
        tested += 1
        for _ in range(6):
            i, j = rng.sample(rest, 2)
            xi = {v: F(rng.randint(-6, 6), rng.randint(1, 3)) for v in rest}

            def ev(req):
                return sum(w * prod(xi[l] for l in S - req) for S, w in nu.items() if req <= S)
            P, Pi, Pj, Pij = ev(frozenset()), ev(frozenset([i])), ev(frozenset([j])), ev(frozenset([i, j]))
            assert Pi * Pj >= P * Pij
    assert tested > 100
    print("Proposition 7.2: ok (%d measures)" % tested)


if __name__ == "__main__":
    rng = Random(185)
    check_soft(rng)
    check_rayleigh_real_points(rng)
    check_core(rng)
    check_counts(rng)
    check_sets_and_bk(rng)
    check_three(rng)
    check_kappa_determinantal(rng)
    check_lemmas(rng)
    check_theorems(rng)
    check_measures(rng)
    check_tilt_reduction(rng)
    check_goldman(rng)
    check_examples()
    check_detk(rng)
    check_section7()
    check_twovalues(rng)
    print("all checks passed")
