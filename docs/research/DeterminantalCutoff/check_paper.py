"""Exact checks of the statements in paper.tex, in rational arithmetic.

Run: python3 check_paper.py            (a few seconds)
     python3 check_paper.py --explore  (also the tests quoted in the final remarks)

Every numbered statement of the paper is tested on random instances with integer data, and every
number in the examples and figures is recomputed. Nothing here is a proof; the proofs are in the
paper and in the Lean files it cites.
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


# ---------- Section 2: the lemmas ----------

def check_lemmas(rng, trials=150):
    for _ in range(trials):
        d = rng.randint(1, 4)
        # Lemma 2.1: det(M + xA1 + yA2) up to order (1,1), any A1, A2, invertible M.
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
        # Lemma 2.2: B^{-1} - A^{-1} = A^{-1}(E + E B^{-1} E)A^{-1}, positive semidefinite.
        B = rand_pd(rng, d)
        E, _ = rand_psd(rng, d, rng.randint(0, d))
        A = add(B, E)
        Ai, Bi = inv(A), inv(B)
        D = add(Bi, Ai, -1)
        assert D == mul(mul(Ai, add(E, mul(mul(E, Bi), E))), Ai)
        x, y = rand_vec(rng, d), rand_vec(rng, d)
        assert quad(D, x, x) >= 0
        # Lemma 2.3: Gram determinants of a positive semidefinite matrix.
        assert gram_det(D, x, y) >= 0 and gram_det(E, x, y) >= 0
        # Lemma 2.4: det(sU - tV) = (s - t)(s det U - t det V) + st det(U - V) for 2 x 2.
        U = [[F(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(2)] for _ in range(2)]
        V = [[F(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(2)] for _ in range(2)]
        s, t = F(rng.randint(-5, 5), 3), F(rng.randint(-5, 5), 2)
        assert det(add(scal(s, U), scal(t, V), -1)) == \
            (s - t) * (s * det(U) - t * det(V)) + s * t * det(add(U, V, -1))
    print("Lemmas 2.1-2.4: ok")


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
        # Theorem 1.2, for every real c.
        lhs = quad(W, x, x) * quad(W, y, y) - (dA - c * dB) * (
            dA * gram_det(Ai, x, y) - c * dB * gram_det(Bi, x, y))
        assert lhs == quad(W, x, y) ** 2 + c * dA * dB * gram_det(D, x, y)
        # Remark 3.1: the trace formula for the gap, any ranks, B positive definite.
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
        # Theorem 1.4: B and E only positive semidefinite (often singular), c >= 0.
        Bs, _ = rand_psd(rng, d, rng.randint(0, d))
        Es, _ = rand_psd(rng, d, rng.randint(0, d))
        cs = abs(c)
        q = cutoff_poly(A1, A2, Bs, Es, cs)
        assert q[0][0] * (q[1][1] if d >= 2 else 0) <= q[1][0] * q[0][1]
        # c in [0, 1]: nonnegative coefficients.
        if cs <= 1:
            assert all(v >= 0 for row in q for v in row)
    assert strict > trials // 4
    print("Theorems 1.2 and 1.4 and Remark 3.1: ok")


# ---------- Theorem 1.1, Corollary 1.3 and Section 4: measures ----------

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
        # Lemma 4.1 and Remark 4.2: weights of {i in S} and {i, j in S}; Cov(1_i, 1_j) = -K_ij^2.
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
        assert gap >= 0                                  # Theorem 1.1
        # Corollary 1.3: the formula with F0 = C + sum over e outside R, and F = F0 + E.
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
        # Remark 4.3: the coefficient form, with A and B not containing v_i and v_j.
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
        # Remark 4.4: the same after an external field on all elements.
        lam = [F(rng.randint(0, 4), rng.randint(1, 3)) for _ in range(m)]
        tilted = {S: w * prod(lam[e] for e in S) for S, w in a.items()}
        res = cov_given(tilted, lambda S: S & R, i, j)
        assert res is None or res[0] >= 0
        # Remark 4.5: for C = 0, passing to complements gives Goldman's formulation.
        if homogeneous:
            comp = {frozenset(range(m)) - S: w for S, w in a.items()}
            res2 = cov_given(comp, lambda S: not R <= S, i, j)
            assert res2 is not None and res2[0] == gap
            bases_checked += 1
    assert min(formula_checked, bases_checked, corollary_checked, void_checked) > 10, \
        (formula_checked, bases_checked, corollary_checked, void_checked)
    print("Theorem 1.1, Corollary 1.3, Lemma 4.1 and the remarks of Section 4: ok")


def check_goldman(rng, trials=80):
    """Remark 4.5 and the paragraphs after Figure 1: the comparison with Goldman's Theorem 1."""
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
        # Section 6.1: the alternating sum gives the weights of {S meets every R_t}.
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
    print("Comparison with Goldman's Theorem 1, the reduction to C = 0 and Section 6.1: ok")


def prod(xs):
    out = F(1)
    for x in xs:
        out *= x
    return out


def check_tilt_reduction(rng, trials=60):
    """Remark 4.6: weight 1 - c on the configurations missing R is conditioning one dimension up."""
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
    print("Remark 4.6: ok")


# ---------- Section 5: the examples ----------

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
    # Proposition 5.1: B = E = I_d, a = e_1, b = e_2 gives gap c * 2^(d-2).
    for d in range(2, 6):
        I = identity(d)
        e1, e2 = [int(k == 0) for k in range(d)], [int(k == 1) for k in range(d)]
        for c in (F(-3), F(-1, 2), F(0), F(1, 3), F(1), F(5)):
            p = cutoff_poly(outer(e1), outer(e2), I, I, c)
            assert p[1][0] * p[0][1] - p[0][0] * p[1][1] == c * 2 ** (d - 2)
            assert (p[0][0], p[1][0], p[1][1]) == (2 ** d - c, 2 ** (d - 1) - c, 2 ** (d - 2) - c)
    # Example 5.2 and Figure 1: three coordinates, a pair of parallel vectors on each.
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
    # Corollary 1.3 for it: F0 = I, F = 2I, W = 3I; the square vanishes and the second term is 2.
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
    # Proposition 5.3: (x + y + z)^3 - (x + y)^3 vanishes at x = y = 1 + i/2, z = x * (-3 + i sqrt 3).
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
    print("Section 5 examples and Figure 1: ok")


# ---------- final remarks: tests that are not theorems ----------

def count_law(mats):
    """Coefficients of det(sum_j z_j mats[j]), by multilinearity in the columns."""
    n, d = len(mats), len(mats[0])
    out = {}

    def rec(k, cols, mono):
        if k == d:
            c = det([[cols[q][r] for q in range(d)] for r in range(d)])
            if c:
                out[mono] = out.get(mono, 0) + c
            return
        for j in range(n):
            col = [mats[j][r][k] for r in range(d)]
            if any(col):
                rec(k + 1, cols + [col], mono[:j] + (mono[j] + 1,) + mono[j + 1:])

    rec(0, [], (0,) * n)
    return out


def table(law, w, d):
    M = [[0] * (d + 1) for _ in range(d + 1)]
    for mono, c in law.items():
        t = c
        for r in range(2, len(mono)):
            t *= w[r][mono[r]]
        M[mono[0]][mono[1]] += t
    return M


def minors(M, d):
    """(no 2x2 minor violates the inequality, some minor is not trivially satisfied,
    some such minor is not the one with rows 0, 1 and columns 0, 1)."""
    ok, some, beyond = True, False, False
    for i1 in range(d + 1):
        for i2 in range(i1 + 1, d + 1):
            for j1 in range(d + 1):
                for j2 in range(j1 + 1, d + 1):
                    lhs = M[i1][j1] * M[i2][j2]
                    ok = ok and lhs <= M[i1][j2] * M[i2][j1]
                    if lhs > 0:
                        some = True
                        beyond = beyond or (i1, i2, j1, j2) != (0, 1, 0, 1)
    return ok, some, beyond


def explore(seed=20261208):
    """Question 6.2 and Section 6.1: all 2x2 minors of the table of the counts of blocks 1, 2,
    with conditions on the other blocks. An instance is counted only if some minor has a nonzero
    left-hand side, and for one or two sets only if that minor is not the one already known."""
    rng = Random(seed)
    total = {"one set": 0, "two sets": 0, "three sets": 0, "bounds": 0}
    for d, n, trials in [(4, 4, 150), (5, 4, 80), (5, 5, 60), (6, 5, 8)]:
        for _ in range(trials):
            mats = [rand_psd(rng, d, rng.randint(2, d))[0] for _ in range(n)]
            law = count_law(mats)
            free, hit = [1] * (d + 1), [0] + [1] * d
            cases = [("one set", [free, free, hit] + [free] * (n - 3)),
                     ("two sets", [free, free, hit, hit] + [free] * (n - 4))]
            if n >= 5:
                cases.append(("three sets", [free, free, hit, hit, hit] + [free] * (n - 5)))
            for _ in range(4):
                w = [free, free]
                for r in range(2, n):
                    lo = rng.randint(0, 1)
                    hi = rng.randint(max(lo, 1), d)
                    w.append([int(lo <= k <= hi) for k in range(d + 1)])
                cases.append(("bounds", w))
            for name, w in cases:
                ok, some, beyond = minors(table(law, w, d), d)
                assert ok, (name, mats, w)
                if beyond if name in ("one set", "two sets") else some:
                    total[name] += 1
    print("exploration, instances with a minor that is not trivial and not known, no violation:", total)


if __name__ == "__main__":
    rng = Random(185)
    check_lemmas(rng)
    check_theorems(rng)
    check_measures(rng)
    check_tilt_reduction(rng)
    check_goldman(rng)
    check_examples()
    if "--explore" in sys.argv:
        explore()
    print("all checks passed")
