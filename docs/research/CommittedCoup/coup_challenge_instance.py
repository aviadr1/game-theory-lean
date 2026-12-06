#!/usr/bin/env python3
"""When is "challenge iff you hold a Duke" an equilibrium for a bluffed second Tax?

The ThreeSeatHistory.md opening: 15 cards with 3 Dukes, A and the two rivals B and C hold two
cards each, A takes Tax a second time after the tells steady then nervous.  The history is
3/20 as likely if A is bluffing and 15/64 as likely if A holds a Duke.  B decides first and a
challenge by B pre-empts C.  A caught bluff costs A a card and is worth `s` to a rival who did not
challenge and 1 to the challenger; a wrong challenge costs the challenger L cards; a Tax that
stands costs each rival K cards (K is what 3 coins are worth).  Enumerates every pure equilibrium
(coupled_audit.py) and reports the K range where each kind exists.  The claimant's decision to
bluff is not modelled.
"""
from fractions import Fraction as F

from coupled_audit import hands, tables, utilities


def equilibria(N, m, r, f, t, K, L=F(1), s=F(1)):
    """Return the set of fraud-survival values over all pure equilibria."""
    W = list(hands(N, m, r, 2))
    base = sum(p * f for c, p in W if c[0] == 0)
    tabs = tables(r, m)
    found = set()
    for pB in tabs:
        for pC in tabs:
            ub, uc, sv = utilities(W, True, f, t, F(1), L, K, s, pB, pC)
            if all(utilities(W, True, f, t, F(1), L, K, s, q, pC)[0] <= ub for q in tabs) and \
               all(utilities(W, True, f, t, F(1), L, K, s, pB, q)[1] <= uc for q in tabs):
                found.add(sv / base)
    return found


def thresholds(N, m, r, f, t, L=F(1), s=F(1), step=F(1, 100)):
    """First K with a survival-0 equilibrium, and first K with no positive-survival equilibrium."""
    onset = vanish = None
    for i in range(101):
        K = step * i
        e = equilibria(N, m, r, f, t, K, L, s)
        if onset is None and F(0) in e:
            onset = K
        if onset is not None and vanish is None and e == {F(0)}:
            vanish = K
    return onset, vanish


if __name__ == "__main__":
    f, t = F(3, 20), F(15, 64)
    print("survival under 'challenge iff you hold a Duke': 42/143 =", float(F(42, 143)))
    cases = [("base (15 cards, 3 Dukes, L=1)", 15, 3, 2, f, t, F(1)),
             ("wrong challenge costs 1/2", 15, 3, 2, f, t, F(1, 2)),
             ("wrong challenge costs 2", 15, 3, 2, f, t, F(2)),
             ("tells 9/10 vs 3/10", 15, 3, 2, F(9, 10), F(3, 10), F(1)),
             ("12 cards, 3 Dukes", 12, 3, 2, f, t, F(1)),
             ("20 cards, 4 Dukes", 20, 4, 2, f, t, F(1))]
    for name, N, m, r, ff, tt, L in cases:
        on, va = thresholds(N, m, r, ff, tt, L)
        print(f"{name}: a survival-0 equilibrium first appears at K={float(on) if on is not None else None}; "
              f"no positive-survival equilibrium from K={float(va) if va is not None else None}")
