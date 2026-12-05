"""Cross-multiply conditional event probabilities on sparse, nonidentical urn laws."""
from bisect import bisect_right
from collections import Counter
from math import prod
from random import Random


def assignments(weights):
    n = len(weights[0])
    distribution = {(0,) * n: 1}
    for row in weights:
        updated = Counter()
        for state, mass in distribution.items():
            for urn, weight in enumerate(row):
                if weight:
                    next_state = list(state)
                    next_state[urn] += 1
                    updated[tuple(next_state)] += mass * weight
        distribution = updated
    assert sum(distribution.values()) == prod(map(sum, weights))
    return distribution


def increasing_event(rng, cuts, indices):
    corners = [tuple(rng.randrange(len(cuts[j]) + 1) for j in indices)
               for _ in range(rng.randint(1, 3))]
    return lambda x: any(all(x[j] >= v for j, v in zip(indices, corner)) for corner in corners)


def check(seed=712012, models=120):
    rng = Random(seed)
    comparisons = nonconstant = wide = 0
    for case in range(models):
        n, m = 5, 4 + case % 4
        weights = [[rng.choice([0, 0, 1, 1, 2, 6]) for _ in range(n)] for _ in range(m)]
        for row in weights:
            if not any(row):
                row[rng.randrange(n)] = 1
        if case % 3 == 0:
            weights[0] = [1, 0, 0, 0, 0]
        cuts = [sorted(rng.sample(range(1, m + 1), rng.choice([1, 1, 2, 3]))) for _ in range(n)]
        wide += any(max(b - a for a, b in zip([0] + cs, cs + [m + 1])) >= 3 for cs in cuts)
        reports = Counter()
        for x, mass in assignments(weights).items():
            reports[tuple(bisect_right(cs, y) for cs, y in zip(cuts, x))] += mass

        for _ in range(20):
            order = rng.sample(range(n), n)
            fixed = order[:rng.randrange(3)]
            remaining = order[len(fixed):]
            pivot = rng.randrange(1, len(remaining))
            left = increasing_event(rng, cuts, remaining[:pivot])
            right = increasing_event(rng, cuts, remaining[pivot:])
            cells = {}
            for x, mass in reports.items():
                key = tuple(x[j] for j in fixed)
                table = cells.setdefault(key, [0] * 4)
                table[2 * left(x) + right(x)] += mass
            for key, (a, b, c, d) in cells.items():
                assert a * d <= b * c, (case, weights, cuts, fixed, key, a, b, c, d)
                comparisons += 1
                nonconstant += bool((a + b) * (c + d) * (a + c) * (b + d))
    print(f"{models} models, {wide} with wide bins, {comparisons} conditional pairs, "
          f"{nonconstant} with both tests nonconstant")


if __name__ == "__main__":
    check()
