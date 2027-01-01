"""Checks of the explicit numbers and identities in paper.tex, in exact rational arithmetic.

Run: python3 check_paper.py            (a few seconds, standard library only)

These are tests of matrices, constants, figures and algebraic identities, the latter on random rational
data; the pinning lemma of Section 7 is tested over finite fields. They are not proofs, and they do
not test the limit arguments of the paper.
"""
from fractions import Fraction as F
from itertools import product
from random import Random

rng = Random(247276)


def mul(A, B):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*B)] for r in A]


def tr(A):
    return [list(r) for r in zip(*A)]


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def diag(*d):
    return [[F(d[i]) if i == j else F(0) for j in range(len(d))] for i in range(len(d))]


def vec(A, v):
    return [sum(x * y for x, y in zip(r, v)) for r in A]


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def det3(A):
    a, b, c = A
    return dot(a, [b[1] * c[2] - b[2] * c[1], b[2] * c[0] - b[0] * c[2], b[0] * c[1] - b[1] * c[0]])


def cross(u, v):
    return [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]


def rat(k=9):
    return F(rng.randint(-k, k), rng.randint(1, 5))


IOTA = [[F(x, 2) for x in r] for r in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]
U1 = eye(3)
U2 = [[F(x, 5) for x in r] for r in ((5, 0, 0), (0, 3, -4), (0, 4, 3))]
U3 = [[F(x, 5) for x in r] for r in ((3, -4, 0), (4, 3, 0), (0, 0, 5))]
DELTA = diag(F(3, 2), F(2, 3), 1)


def kernel(M, s):
    """The matrix with Q 1 = 1 and Q iota(v) = s iota(M v)."""
    core = mul(mul(IOTA, M), tr(IOTA))
    return [[F(1, 4) + s * x for x in r] for r in core]


def check_kernels():
    assert mul(tr(IOTA), IOTA) == eye(3) and [sum(c) for c in zip(*IOTA)] == [0, 0, 0]
    assert all(dot(g, g) == F(3, 4) for g in IOTA)
    for U in (U1, U2, U3):
        assert mul(U, tr(U)) == eye(3) and det3(U) == 1
    for s, Ms, low in ((F(1, 8), (U1, U2, U3), F(1, 8)), (F(1, 6), (U1, U2, U3, DELTA), F(1, 16))):
        for M in Ms:
            Q = kernel(M, s)
            assert min(map(min, Q)) >= low
            assert all(sum(r) == 1 for r in Q) and all(sum(c) == 1 for c in zip(*Q))
            v = [rat() for _ in range(3)]
            assert vec(Q, vec(IOTA, v)) == [s * x for x in vec(IOTA, vec(M, v))]
            assert vec(Q, [1] * 4) == [1] * 4
    assert det3(DELTA) == 1
    print("the kernels of Sections 8 and 9: ok")


def check_free():
    five = {"a": U2, "A": tr(U2), "b": U3, "B": tr(U3)}
    five = {k: [[int(5 * x) for x in r] for r in M] for k, M in five.items()}
    e = {"a": (0, 1, 3), "A": (0, 1, 2), "b": (1, 3, 0), "B": (1, 2, 0)}
    inverse = {"a": "A", "A": "a", "b": "B", "B": "b"}
    multiples = {k: {tuple(c * x % 5 for x in v): c for c in range(5)} for k, v in e.items()}
    for h, M in five.items():
        assert all(tuple(x % 5 for x in c) in multiples[h] for c in zip(*M))
        for g in five:
            image = tuple(x % 5 for x in vec(M, e[g]))
            assert multiples[h][image] != 0 if inverse[g] != h else image == (0, 0, 0)
    gens = [U2, tr(U2), U3, tr(U3)]
    for _ in range(200):                        # Lemma 8.2 (ii) on finite pieces of orbits
        z = tuple(F(rng.randint(-2, 2)) for _ in range(3))
        if not any(z):
            continue
        S = {z}
        for _ in range(rng.randint(0, 40)):
            S.add(tuple(vec(rng.choice(gens), rng.choice(sorted(S)))))
        assert sum(len({tuple(vec(U, p)) for p in S} ^ S) for U in (U2, U3)) >= 2 * len(S)
    print("Lemma 8.2: ok")


def check_rounding_example():
    # p_min = 1/3 - sqrt(2)/10, bounded with 1.4142 < sqrt(2) < 1.4143
    low = F(1, 3) - F(14143, 100000)
    assert low > F(19, 100) and 3 * low > F(1, 2) and low / 4 > F(1, 21)
    for _ in range(50):
        y = [rat() for _ in range(3)]
        for U in (U1, U2, U3):
            Q, x = kernel(U, F(1, 8)), vec(U, y)
            t = [F(1, 2) + F(1, 4) * c for c in vec(IOTA, y)]
            assert vec(Q, t) == [F(1, 2) + F(1, 32) * c for c in vec(IOTA, x)]
        assert vec(U2, y)[1] == F(1, 5) * (3 * y[1] - 4 * y[2])
    print("Section 8, still plan and constants: ok")


def check_section9():
    c = F(1, 3) * F(3, 5) * (1 - F(1, 4) ** 5) / (1 - F(1, 4) ** 3)
    assert c == F(341, 1680)
    M = (U1, U2, U3, DELTA)
    w = ([1, 0, 0], vec(tr(U2), [0, 1, 0]), [-t for t in vec(tr(U3), [1, 1, 0])], [0, 0, 0])
    assert max(dot(v, v) for v in w) == 2                              # |V.w| <= 2 sqrt 2
    assert F(3, 4) * 2 <= F(9, 4)                                      # |r| <= 3/2
    l = lambda x: (x[0], x[1], -x[0] - x[1])
    for _ in range(50):
        x, p4 = [rat() for _ in range(3)], rng.choice((F(0), F(1, 4)))
        eps = F(1, rng.randint(50, 400))
        p = [F(1, 3) * (1 - p4) + eps * v for v in l(x)] + [p4]
        assert sum(p) == 1
        inverse = [tr(U1), tr(U2), tr(U3), diag(F(2, 3), F(3, 2), 1)]
        reward = 0
        for k in range(4):
            y = vec(inverse[k], x)
            assert vec(M[k], y) == x
            reward += p[k] * F(1, 4) * sum(dot(g, y) * dot(g, w[k]) for g in IOTA)
            t = [F(1, 2) + F(1, 2) * v for v in vec(IOTA, y)]
            assert vec(kernel(M[k], F(1, 6)), t) == [F(1, 2) + F(1, 12) * v for v in vec(IOTA, x)]
        assert reward == eps / 4 * (x[0] ** 2 + x[1] ** 2 + (x[0] + x[1]) ** 2)
        # E[W_t] = M V, with V = iota^T z
        z = [rat() for _ in range(4)]
        V = vec(tr(IOTA), z)
        for Mk in M:
            Q = kernel(Mk, F(1, 6))
            W = [24 * sum(F(1, 4) * IOTA[a][i] * dot(Q[a], z) for a in range(4)) for i in range(3)]
            assert W == vec(Mk, V)
        # linear algebra of Proposition 9.4
        a, b = [rat() for _ in range(3)], [rat() for _ in range(3)]
        assert cross(vec(DELTA, a), vec(DELTA, b)) == vec(diag(F(2, 3), F(3, 2), 1), cross(a, b))
        assert dot(cross([1, 0, 0], a), a) == 0
    for eps in (F(1, 50), F(1, 1000)):
        beta, big = c * eps / 8, 10 ** 4 / eps ** 7
        delta = 2 / (big * eps ** 3 * beta)
        assert delta == F(16, 10 ** 4) / c * eps ** 3 <= eps ** 3 / 100
        assert c * eps / 2 - F(3, 2) * beta - 3 * delta > c * eps / 4
        assert F(1, 4) - F(3, 2) * eps >= F(1, 5) and F(1, 3) - F(3, 2) * eps >= F(1, 5)
        assert big + F(3, 2) <= 2 * big
    assert F(2, 3) / F(9, 4) == F(8, 27) and F(3, 2) / F(4, 9) == F(27, 8)
    assert F(27, 8) * F(355, 226) < 6                                  # 355/226 > pi/2
    for s in (F(12), F(100), F(10 ** 4)):
        assert s / 6 - 1 >= s / 12 and 6 * (s + 1) <= 7 * s and 6 * s + 1 <= 7 * s
        assert (s - 1) / 6 >= s / 12 and 7 * s < 100 * s / 12
    print("Section 9: ok")


def check_noise_algebra():
    # the additive noise lemma
    for _ in range(50):
        r, e = rng.randint(2, 6), F(1, rng.randint(13, 100))
        g = 2 * r * e
        assert F(1, r) - (1 - g) * (F(1, r) + 2 * e) == 2 * g * e
    # Q and P respect the splitting, and P = D_d^{-1} Q^T D_c
    for _ in range(50):
        q = [[F(rng.randint(0, 5)) for _ in range(2)] for _ in range(4)]
        mu, nu = [sum(r) for r in q], [sum(c) for c in zip(*q)]
        if not all(mu) or not all(nu):
            continue
        total = sum(mu)
        q = [[x / total for x in r] for r in q]
        mu, nu = [x / total for x in mu], [x / total for x in nu]
        Q = [[q[a][b] / mu[a] for b in range(2)] for a in range(4)]
        P = [[q[a][b] / nu[b] for a in range(4)] for b in range(2)]
        assert vec(tr(Q), mu) == nu and vec(tr(P), nu) == mu
        assert P == [[mu[a] * Q[a][b] / nu[b] for a in range(4)] for b in range(2)]
        assert dot(mu, vec(Q, [nu[1], -nu[0]])) == 0
    print("identities of Sections 5 and 6: ok")


def check_figures_and_examples():
    D, beta = [F(1, 32), F(1, 16), F(1, 8), F(1, 4)], [F(1, 64), F(1, 32), F(1, 16)]
    assert all(beta[k] == D[k] / 2 == D[k + 1] / 4 for k in range(3))
    for N in (6, 10):
        law = {F(1, 2 ** k): F(1, N) for k in range(1, N + 1)}
        double = {2 * x: m for x, m in law.items()}
        assert sum(abs(law.get(x, 0) - double.get(x, 0)) for x in set(law) | set(double)) == F(2, N)
    # Example 1.5: the expected action probability given a
    for c, a in product((F(1, 2), F(1, 4)), (0, 1)):
        m, d = rat(), rat()
        cond = [(1 + c * (-1) ** (a + b)) / 2 for b in (0, 1)]
        assert sum(cond) == 1 and sum(p * (m + (-1) ** b * d) for b, p in enumerate(cond)) == m + (-1) ** a * c * d
    assert F(1, 2) - F(1, 2) * F(1, 2) == F(1, 4) and 1 - F(1, 2) * F(9, 10) == F(11, 20)
    print("figures and small examples: ok")


# ---- The pinning lemma of Section 7. It holds over every field. Over a finite field the closure of the
# lists A_d, B_c is finite, so the lemma can be tested on every subspace S of every source space.
# For random edge maps T of rank <= 2:  pinned edge: T K = T S, dim <= 1;  other edge: T K = im T, dim 2;
# in both cases T K = hat(T S), computed from T S and the target vertex only.

def rref(rows, p):
    rows = [list(r) for r in rows]; out = []; n = len(rows[0]) if rows else 0
    for c in range(n):
        i = next((i for i, r in enumerate(rows) if r[c] % p), None)
        if i is None: continue
        r = rows.pop(i); inv = pow(r[c], -1, p); r = [x * inv % p for x in r]
        rows = [[(x - s[c] * y) % p for x, y in zip(s, r)] for s in rows]
        out = [[(x - s[c] * y) % p for x, y in zip(s, r)] for s in out] + [r]
    return tuple(map(tuple, out))

def null(rows, n, p):
    R = rref(rows, p) if rows else ()
    piv = [next(i for i, x in enumerate(r) if x) for r in R]; B = []
    for f in (i for i in range(n) if i not in piv):
        v = [0] * n; v[f] = 1
        for r, c in zip(R, piv): v[c] = -r[f] % p
        B.append(v)
    return rref(B, p) if B else ()

def span(B, p): return rref(B, p) if B else ()

def image(T, K, p): return span([[sum(a * b for a, b in zip(r, k)) % p for r in T] for k in K], p)

def ann(L, n, p): return null(L, n, p)                       # equations of L

def pre_eq(T, L, p):                                          # equations of T^{-1}(L)
    m, n = len(T), len(T[0])
    return [[sum(e[i] * T[i][j] for i in range(m)) % p for j in range(n)] for e in ann(L, m, p)]

def meet(L, M, n, p): return null(list(ann(L, n, p)) + list(ann(M, n, p)), n, p)

def subspaces(n, p):
    vs = list(product(range(p), repeat=n)); S = {()}
    for k in range(1, n + 1):
        S |= {span(list(s) + [v], p) for s in list(S) if len(s) == k - 1 for v in vs}
    return S

def full(n): return [[int(i == j) for j in range(n)] for i in range(n)]

def pinning_test(p, src, tgt, E, rank):
    edges = []
    for _ in range(E):
        d, c = rng.randrange(len(src)), rng.randrange(len(tgt)); r = rng.randint(0, rank)
        L = [[rng.randrange(p) for _ in range(r)] for _ in range(tgt[c])]
        R = [[rng.randrange(p) for _ in range(src[d])] for _ in range(r)]
        edges.append((d, c, [[sum(L[i][k] * R[k][j] for k in range(r)) % p for j in range(src[d])]
                             for i in range(tgt[c])]))
    im = [image(T, full(src[d]), p) for d, c, T in edges]
    B = {(c, ()) for c in range(len(tgt))}
    for (e, f) in product(range(E), repeat=2):
        if edges[e][1] == edges[f][1]:
            I = meet(im[e], im[f], tgt[edges[e][1]], p)
            if len(I) <= 1: B.add((edges[e][1], I))
    while True:                                               # closure
        new = set(B)
        for d in range(len(src)):
            at = [e for e in range(E) if edges[e][0] == d]
            Ks = {tuple(map(tuple, full(src[d])))}
            for e in at:                                      # intersections over all sets of edges
                pre = {null(pre_eq(edges[e][2], L, p), src[d], p) for c, L in B if c == edges[e][1]}
                Ks |= {meet(K, M, src[d], p) for K in Ks for M in pre}
            for K in Ks:
                for e in at:
                    I = image(edges[e][2], K, p)
                    if len(I) <= 1: new.add((edges[e][1], I))
        if new == B: break
        B = new
    def A(c, S):
        if len(S) == 1 and (c, S) not in B:
            P = {im[e] for e in range(E) if edges[e][1] == c and len(im[e]) == 2
                 and span(list(im[e]) + list(S), p) == im[e]}
            if len(P) == 1: return P.pop()
        return S
    bad = n = free = 0
    for d in range(len(src)):
        at = [e for e in range(E) if edges[e][0] == d]
        for S in subspaces(src[d], p):
            pin = [e for e in at if (edges[e][1], image(edges[e][2], S, p)) in B]
            K = null([q for e in pin for q in pre_eq(edges[e][2], image(edges[e][2], S, p), p)], src[d], p)
            for e in at:
                TS, TK = image(edges[e][2], S, p), image(edges[e][2], K, p); n += 1
                ok = TK == A(edges[e][1], TS)
                ok &= (TK == TS and len(TK) <= 1) if e in pin else (TK == im[e] and len(TK) == 2)
                free += TK != TS; bad += not ok
    return bad, n, free


def check_pinning():
    tot = [0, 0, 0]
    for p in (2, 3, 5):
        for _ in range(120 if p < 5 else 40):
            src = [rng.randint(1, 3) for _ in range(rng.randint(1, 2))]
            tgt = [rng.randint(1, 3) for _ in range(rng.randint(1, 2))]
            tot = [a + b for a, b in zip(tot, pinning_test(p, src, tgt, rng.randint(1, 4), 2))]
    control = sum(pinning_test(3, [3], [3], 3, 3)[0] for _ in range(40))
    assert tot[0] == 0 and tot[2] > 0
    assert control > 0      # maps of rank 3 violate the lemma, so the test can fail
    print("pinning lemma of Section 7 over F_2, F_3, F_5: ok (%d cases)" % tot[1])


if __name__ == "__main__":
    check_figures_and_examples()
    check_noise_algebra()
    check_kernels()
    check_free()
    check_rounding_example()
    check_section9()
    check_pinning()
    print("all checks passed")
