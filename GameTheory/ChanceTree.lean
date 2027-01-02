import GameTheory.Rational

/-!
# Binary chance trees

Use `ChanceTree.bind` to draw again depending on a previous outcome.
`ChanceTree.expect` evaluates the payoff using exact rational arithmetic.
As in `Prob.mix`, the second branch has probability `p`.
-/

namespace GameTheory

/-- A finite distribution presented as a tree of conditional draws. -/
inductive ChanceTree (α : Type) where
  /-- Return a fixed outcome. -/
  | pure (a : α)
  /-- Follow the first child with probability `1 - p` and the second with probability `p`. -/
  | fork (p : Prob) (first second : ChanceTree α)

namespace ChanceTree

variable {α β : Type}

/-- Average a continuation payoff over the tree. -/
def expect (d : ChanceTree α) (f : α → RatVal) : RatVal :=
  match d with
  | .pure a => f a
  | .fork p l r => p.mix (l.expect f) (r.expect f)

/-- Each outcome chooses the next chance tree. -/
def bind (d : ChanceTree α) (k : α → ChanceTree β) : ChanceTree β :=
  match d with
  | .pure a => k a
  | .fork p l r => .fork p (l.bind k) (r.bind k)

/-- Evaluate a two-stage draw by first evaluating its continuations. -/
theorem expect_bind (d : ChanceTree α) (k : α → ChanceTree β) (f : β → RatVal) :
    (d.bind k).expect f = d.expect (fun a => (k a).expect f) := by
  induction d with
  | pure => rfl
  | fork p l r ihl ihr => rw [bind, expect, ihl, ihr, expect]

/-- A constant payoff keeps its value. Use `RatVal.eq` since denominators can grow. -/
theorem expect_const (d : ChanceTree α) (v : RatVal) :
    RatVal.eq (d.expect (fun _ => v)) v := by
  induction d with
  | pure => rfl
  | fork p l r ihl ihr =>
    simp only [expect, Prob.mix, Prob.toRat, Prob.comp, RatVal.add, RatVal.mul, RatVal.eq] at *
    grind

-- Succeed with probability 1/3, then retry with probability 1/2 only on failure.
-- The total success probability is 1/3 + (2/3) * (1/2) = 2/3.
example :
    let first : ChanceTree Bool := .fork ⟨1, 3, by decide, by decide, by decide⟩
      (.pure false) (.pure true)
    let retry : Bool → ChanceTree Bool := fun ok =>
      if ok then .pure true
      else .fork ⟨1, 2, by decide, by decide, by decide⟩ (.pure false) (.pure true)
    RatVal.eq ((first.bind retry).expect fun ok => if ok then .ofInt 1 else .zero)
      ⟨2, 3, by decide⟩ := by
  unfold RatVal.eq
  decide +kernel

end ChanceTree
end GameTheory
