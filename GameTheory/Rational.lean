/-
# Exact Rational Values & Probabilities (Dependency-Free)

Minimal exact rational arithmetic (`RatVal`) and probability weights (`Prob`,
representing `num / den ∈ [0, 1]`) for imperfect-information extensive-form games
(2-player and 3-player Kuhn Poker, Leduc Hold'em, behavioral Nash equilibria,
and LP-duality / CFR certificates) with zero Mathlib or floating-point dependencies.
-/

namespace GameTheory

/-- An exact rational value `num / den` with strictly positive denominator `den > 0`. -/
structure RatVal where
  num : Int
  den : Int
  den_pos : 0 < den

namespace RatVal

def zero : RatVal := ⟨0, 1, by omega⟩

def ofInt (z : Int) : RatVal := ⟨z, 1, by omega⟩

def neg (a : RatVal) : RatVal where
  num := -a.num
  den := a.den
  den_pos := a.den_pos

def add (a b : RatVal) : RatVal where
  num := a.num * b.den + b.num * a.den
  den := a.den * b.den
  den_pos := Int.mul_pos a.den_pos b.den_pos

def mul (a b : RatVal) : RatVal where
  num := a.num * b.num
  den := a.den * b.den
  den_pos := Int.mul_pos a.den_pos b.den_pos

/-- Exact rational inequality `a ≤ b` via cross-multiplication. -/
def le (a b : RatVal) : Prop :=
  a.num * b.den ≤ b.num * a.den

/-- Exact rational equality `a = b` via cross-multiplication. -/
def eq (a b : RatVal) : Prop :=
  a.num * b.den = b.num * a.den

/-- Sum of a list of exact rationals. -/
def sumList (xs : List RatVal) : RatVal :=
  xs.foldl RatVal.add RatVal.zero

end RatVal

/-- An exact rational probability `p = num / den ∈ [0, 1]`. -/
structure Prob where
  num : Int
  den : Int
  den_pos : 0 < den
  ge_zero : 0 ≤ num
  le_den : num ≤ den

namespace Prob

def zero : Prob := ⟨0, 1, by omega, by omega, by omega⟩

def one : Prob := ⟨1, 1, by omega, by omega, by omega⟩

def toRat (p : Prob) : RatVal :=
  ⟨p.num, p.den, p.den_pos⟩

def comp (p : Prob) : Prob where
  num := p.den - p.num
  den := p.den
  den_pos := p.den_pos
  ge_zero := by have := p.le_den; omega
  le_den := by have := p.ge_zero; omega

/-- Convex combination `(1 - p) * v0 + p * v1` of two rational payoffs. -/
def mix (p : Prob) (v0 v1 : RatVal) : RatVal :=
  (p.comp.toRat.mul v0).add (p.toRat.mul v1)

/-- Convex combination `(1 - p) * v0 + p * v1` of two triples of rational payoffs. -/
def mix3 (p : Prob) (v0 v1 : RatVal × RatVal × RatVal) : RatVal × RatVal × RatVal :=
  (p.mix v0.1 v1.1, p.mix v0.2.1 v1.2.1, p.mix v0.2.2 v1.2.2)

end Prob

end GameTheory
