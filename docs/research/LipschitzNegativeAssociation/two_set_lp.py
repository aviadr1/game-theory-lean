"""Linear programs behind the evidence in OPEN_QUESTIONS.md.

For an up-set U and a down-set D of {0,1}^n, alpha(U, D) is the largest probability that one point of
an exchangeable pair is in U and the other in D, over all pairs with
    E (A(X) - A(Y)) (B(X) - B(Y)) <= 0   for all up-sets A, B on disjoint sets of coordinates.
Every split I | J of the coordinates and every pair of up-sets is a constraint; nothing is relaxed.
The solver (HiGHS) works in floating point, so the printed values are computed, not proved. For the
last example the script also checks a primal and a dual solution in exact rational arithmetic.

Usage:  python two_set_lp.py        (needs numpy and scipy; under a minute)
"""
from fractions import Fraction
from itertools import combinations

import numpy as np
from scipy.optimize import linprog


def upsets(k):
    """All up-sets of {0,1}^k as bit masks over the 2^k points."""
    if k == 0:
        return [0, 1]
    half = upsets(k - 1)
    size = 1 << (k - 1)
    return [a | (b << size) for a in half for b in half if a & ~b == 0]


UP = {k: upsets(k) for k in range(1, 6)}


def lift(masks, coords, n):
    """Tables on {0,1}^n of up-sets on the given coordinates, as a 0/1 matrix."""
    index = np.array([sum(((x >> c) & 1) << i for i, c in enumerate(coords)) for x in range(1 << n)])
    table = np.array([[(m >> p) & 1 for p in range(1 << len(coords))] for m in masks], dtype=np.int8)
    return table[:, index]


def above(x, y):
    """Number of coordinates where x is 1 and y is 0."""
    return bin(x & ~y).count("1")


class Pairs:
    """The linear program for one n, solved with constraints added when they are violated."""

    def __init__(self, n, counts_only=False):
        self.n = n
        self.pairs = [(x, y) for x in range(1 << n) for y in range(x, 1 << n)]
        self.x = np.array([p[0] for p in self.pairs])
        self.y = np.array([p[1] for p in self.pairs])
        self.splits = []
        for size in range(1, n // 2 + 1):
            for left in combinations(range(n), size):
                right = tuple(c for c in range(n) if c not in left)
                if 2 * size == n and 0 not in left:
                    continue
                tables = []
                for part in (left, right):
                    k = len(part)
                    masks = UP[k]
                    if counts_only:
                        masks = [sum(1 << p for p in range(1 << k) if bin(p).count("1") >= s)
                                 for s in range(1, k + 1)]
                    masks = [m for m in masks if m not in (0, (1 << (1 << k)) - 1)]
                    full = lift(masks, part, n)
                    tables.append((full[:, self.x] - full[:, self.y]).astype(np.float64))
                self.splits.append(tables)
        self.rows = []

    def solve(self, U, D):
        n = self.n
        inU, inD = np.zeros(1 << n, bool), np.zeros(1 << n, bool)
        inU[list(U)], inD[list(D)] = True, True
        hit = (inU[self.x] & inD[self.y]) | (inU[self.y] & inD[self.x])
        while True:
            matrix = np.array(self.rows) if self.rows else None
            res = linprog(-hit.astype(float), A_ub=matrix, b_ub=None if matrix is None else np.zeros(len(matrix)),
                          A_eq=np.ones((1, len(self.pairs))), b_eq=[1.0], method="highs")
            assert res.status == 0, res.message
            new = []
            for left, right in self.splits:
                value = (left * res.x) @ right.T
                worst = value > 1e-9
                if worst.any():
                    order = np.argsort(-value, axis=None)[:40]
                    for i, j in zip(*np.unravel_index(order, value.shape)):
                        if value[i, j] > 1e-9:
                            new.append(left[i] * right[j])
            if not new:
                return -res.fun, res
            self.rows.extend(new)


def count_pairs(n, m):
    """U = {|x_S| >= k + m}, D = {|x_S| <= k}, one S of each size."""
    for s in range(m, n + 1):
        ones = [bin(x & ((1 << s) - 1)).count("1") for x in range(1 << n)]
        for k in range(s - m + 1):
            yield ([x for x in range(1 << n) if ones[x] >= k + m], [x for x in range(1 << n) if ones[x] <= k])


def farthest(n, D, m):
    """The largest up-set at one-sided distance at least m from D."""
    return [x for x in range(1 << n) if min(above(x, y) for y in D) >= m]


def level(n, f, k):
    return [x for x in range(1 << n) if f(x) <= k]


def down_closure(n, tops):
    return [x for x in range(1 << n) if any(x & ~t == 0 for t in tops)]


def bits(word):
    """The string x_1 x_2 ... as a bit mask, x_1 the lowest bit."""
    return sum(1 << i for i, c in enumerate(word) if c == "1")


def exhaustive(n):
    lp = Pairs(n)
    for m in range(1, n + 1):
        best_count = max(lp.solve(U, D)[0] for U, D in count_pairs(n, m))
        best_all, number = 0.0, 0
        complement = (1 << (1 << n)) - 1
        for up in UP[n]:
            D = [x for x in range(1 << n) if ((complement ^ up) >> x) & 1]
            U = farthest(n, D, m) if D else []
            if U:
                best_all, number = max(best_all, lp.solve(U, D)[0]), number + 1
        print(f"  n={n} m={m}: all {number} pairs {best_all:.6f}, count pairs {best_count:.6f}")


def exact_example():
    """Shifting two coordinates can lower alpha (n = 5, m = 2)."""
    n, m = 5, 2
    before = down_closure(n, [bits(w) for w in ("00011", "01001", "10100")])
    after = down_closure(n, [bits(w) for w in ("00011", "00100", "01001", "11000")])
    lp = Pairs(n)
    all_rows = np.vstack([(l[:, None, :] * r[None, :, :]).reshape(-1, l.shape[1]) for l, r in lp.splits])
    for name, D in (("before", before), ("after", after)):
        U = farthest(n, D, m)
        value, res = lp.solve(U, D)
        hit = [(x in U and y in D) or (y in U and x in D) for x, y in lp.pairs]
        primal = [Fraction(v).limit_denominator(1000) for v in res.x]
        dual = [Fraction(-v).limit_denominator(1000) for v in res.ineqlin.marginals]
        kept = [i for i, v in enumerate(primal) if v]
        feasible = sum(primal) == 1 and min(primal) >= 0 and all(
            sum(int(r[i]) * primal[i] for i in kept) <= 0 for r in all_rows)
        lower = sum(primal[i] for i in kept if hit[i])
        used = [(lp.rows[i], w) for i, w in enumerate(dual) if w]
        upper = max(int(h) - sum(int(r[i]) * w for r, w in used) for i, h in enumerate(hit))
        print(f"  {name}: |U|={len(U)} |D|={len(D)} computed {value:.6f}; exact: a feasible pair with value "
              f"{lower if feasible else 'NOT FEASIBLE'}, a certificate with bound "
              f"{upper if all(w >= 0 for _, w in used) else 'NOT VALID'}")


def main():
    print("All pairs (U, D) at one-sided distance m, U largest possible:")
    for n in (2, 3, 4):
        exhaustive(n)
    print("Six bits, F = number of pairs {1,2},{3,4},{5,6} with a one, D = {F <= 1}, distance 2:")
    n = 6
    D = level(n, lambda x: sum(1 for p in (0b000011, 0b001100, 0b110000) if x & p), 1)
    U = farthest(n, D, 2)
    print(f"  all constraints {Pairs(n).solve(U, D)[0]:.6f}, "
          f"count constraints only {Pairs(n, counts_only=True).solve(U, D)[0]:.6f}")
    print("A shift of two coordinates, n = 5, m = 2:")
    exact_example()


if __name__ == "__main__":
    main()
