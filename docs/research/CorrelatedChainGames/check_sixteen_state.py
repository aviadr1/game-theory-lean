"""Exact checks for sixteen-state.md (standard library only, under a second).

1. The bounds m <= 71/400 and M >= 1/5 of Section 4, in rational arithmetic.
2. The identities of Section 1, on simulated paths of the chain.
"""
from fractions import Fraction as F
import random

G = {(0, 0): ((0, -1), (1, 1)), (0, 1): ((-1, -1), (1, -1)),
     (1, 0): ((1, -1), (-1, 1)), (1, 1): ((-1, -1), (1, 1))}


def check(condition, what):
    if not condition:
        raise SystemExit("FAILED: " + what)


def matrix_value(matrix):
    """Value of a 2 x 2 matrix game; a mixed solution is checked on both sides."""
    (a, b), (c, d) = matrix
    low, high = max(min(a, b), min(c, d)), min(max(a, c), max(b, d))
    if low == high:
        return low
    x, y = (d - c) / (a - b - c + d), (d - b) / (a - b - c + d)
    v = x * a + (1 - x) * c
    check(0 <= x <= 1 and 0 <= y <= 1 and v == x * b + (1 - x) * d
          == y * a + (1 - y) * b == y * c + (1 - y) * d, "optimal strategies")
    return v


def u(p, q):
    weight = {(0, 0): (1 - p) * (1 - q), (0, 1): (1 - p) * q, (1, 0): p * (1 - q), (1, 1): p * q}
    return matrix_value([[sum(weight[s] * G[s][i][j] for s in G) for j in (0, 1)] for i in (0, 1)])


def U(p, q):
    return sum(u(a, b) for a in (p, 1 - p) for b in (q, 1 - q)) / 4


grid = [F(r, 400) for r in range(201)]
few = (F(0), F(1, 4), F(1, 2))
error = 2 * F(1, 800)  # U is 2-Lipschitz, and the grid is 1/800-dense in [0, 1/2]
m_upper = max(min(U(p, q) for q in few) for p in grid) + error
M_lower = min(max(U(p, q) for p in few) for q in grid) - error
check(m_upper <= F(71, 400) and M_lower >= F(1, 5), "bounds of Section 4")
print(f"m <= {m_upper} < {M_lower} <= M")

random.seed(1)
for _ in range(2000):
    k1, k2, l1, l2 = (random.randint(0, 1) for _ in range(4))
    b1, b2, a1, a2 = k1, l2, 0, 0
    for _ in range(12):
        old_k1, old_l2 = k1, l2
        l1, k2 = random.randint(0, 1), random.randint(0, 1)
        k1, l2 = (k1 if l1 else 1 - k1), (l2 if k2 else 1 - l2)
        x, y = k1 ^ old_k1, l2 ^ old_l2
        check((x, y) == (1 - l1, 1 - k2), "both players see both flips")
        a1, a2 = a1 ^ x, a2 ^ y
        check((k1, l2) == (b1 ^ a1, b2 ^ a2), "states from the permanent bits")
print("identities of Section 1 hold on 2000 paths")
print("all checks passed")
