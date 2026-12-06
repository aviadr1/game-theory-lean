"""Enumerate the two-hand guessing benchmark exactly using physical deal weights."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, prod

ROLES = range(5)
HANDS = list(combinations_with_replacement(ROLES, 2))


def ways(hand, removed=()):
    return prod(comb(3 - removed.count(r), hand.count(r)) for r in ROLES)


def guessing_probabilities(overlap):
    public_guess = Fraction()
    informed_guess = Fraction()
    total = Fraction()
    for size in (3, 4):
        for menu in combinations(ROLES, size):
            joint = {}
            for hand in HANDS:
                if not set(hand).issubset(menu):
                    continue
                if hand[0] == hand[1]:
                    menu_given_hand = Fraction(1, 6) if size == 3 else Fraction(0)
                else:
                    menu_given_hand = (overlap if size == 3 else 1 - overlap) / 3
                joint[hand] = Fraction(ways(hand), 105) * menu_given_hand
            total += sum(joint.values())
            public_guess += max(joint.values())
            for rival in HANDS:
                informed_guess += max(
                    probability * Fraction(ways(rival, hand), 78)
                    for hand, probability in joint.items()
                )
    assert total == 1
    return public_guess, informed_guess


if __name__ == "__main__":
    # Endpoints and breakpoints of the affine pieces identified in the proof.
    for overlap, target in [
        (Fraction(0), Fraction(10, 39)),
        (Fraction(1, 6), Fraction(35, 156)),
        (Fraction(1, 4), Fraction(13, 56)),
        (Fraction(1), Fraction(32, 91)),
    ]:
        public, informed = guessing_probabilities(overlap)
        assert informed == target
        if overlap == Fraction(1, 6):
            assert public == Fraction(1, 6)
        print(f"overlap={overlap}  public guess={public}  rival guess={informed}")
