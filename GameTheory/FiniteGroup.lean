/-
# Finite Symmetry Groups for Board Games

This module defines finite symmetry groups used across games in this repository,
starting with:
- `Square`: the 9 cells of a 3×3 grid (`s0`..`s8` in row-major order)
- `D4`: the dihedral group of order 8 (4 rotations + 4 reflections of a square)
- `Z2`: the cyclic group of order 2 (e.g., player/color swap symmetry)

Every group axiom and group-action axiom is formally proved by Lean's kernel.
-/

namespace GameTheory

/-- The 9 squares of a 3×3 board in row-major order:
```
  s0 | s1 | s2
  ---+----+---
  s3 | s4 | s5
  ---+----+---
  s6 | s7 | s8
```
-/
inductive Square where
  | s0 | s1 | s2
  | s3 | s4 | s5
  | s6 | s7 | s8
  deriving DecidableEq, BEq, Repr

namespace Square

def all : List Square :=
  [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8]

theorem mem_all (sq : Square) : sq ∈ all := by
  cases sq <;> simp [all]

theorem all_length : all.length = 9 := rfl

instance : LawfulBEq Square where
  eq_of_beq {a b} h := by revert h; cases a <;> cases b <;> decide
  rfl {a} := by cases a <;> rfl

end Square

/-- The dihedral group `D4` of order 8: symmetries of the 3×3 square.
- `e`: identity
- `r90`, `r180`, `r270`: clockwise rotations by 90°, 180°, 270°
- `fh`: horizontal reflection (left ↔ right)
- `fv`: vertical reflection (top ↔ bottom)
- `fd1`: reflection across the main diagonal (`s0`–`s4`–`s8`)
- `fd2`: reflection across the anti-diagonal (`s2`–`s4`–`s6`)
-/
inductive D4 where
  | e | r90 | r180 | r270
  | fh | fv | fd1 | fd2
  deriving DecidableEq, BEq, Repr

namespace D4

def all : List D4 :=
  [.e, .r90, .r180, .r270, .fh, .fv, .fd1, .fd2]

theorem mem_all (g : D4) : g ∈ all := by
  cases g <;> simp [all]

theorem card : all.length = 8 := rfl

/-- Left action of `D4` on a 3×3 square: where square `sq` moves under `g`. -/
def actSq (g : D4) (sq : Square) : Square :=
  match g, sq with
  | .e, sq => sq
  -- 90° clockwise: (r, c) ↦ (c, 2 - r)
  | .r90, .s0 => .s2 | .r90, .s1 => .s5 | .r90, .s2 => .s8
  | .r90, .s3 => .s1 | .r90, .s4 => .s4 | .r90, .s5 => .s7
  | .r90, .s6 => .s0 | .r90, .s7 => .s3 | .r90, .s8 => .s6
  -- 180° rotation: (r, c) ↦ (2 - r, 2 - c)
  | .r180, .s0 => .s8 | .r180, .s1 => .s7 | .r180, .s2 => .s6
  | .r180, .s3 => .s5 | .r180, .s4 => .s4 | .r180, .s5 => .s3
  | .r180, .s6 => .s2 | .r180, .s7 => .s1 | .r180, .s8 => .s0
  -- 270° clockwise (90° counter-clockwise): (r, c) ↦ (2 - c, r)
  | .r270, .s0 => .s6 | .r270, .s1 => .s3 | .r270, .s2 => .s0
  | .r270, .s3 => .s7 | .r270, .s4 => .s4 | .r270, .s5 => .s1
  | .r270, .s6 => .s8 | .r270, .s7 => .s5 | .r270, .s8 => .s2
  -- Horizontal flip (left ↔ right): (r, c) ↦ (r, 2 - c)
  | .fh, .s0 => .s2 | .fh, .s1 => .s1 | .fh, .s2 => .s0
  | .fh, .s3 => .s5 | .fh, .s4 => .s4 | .fh, .s5 => .s3
  | .fh, .s6 => .s8 | .fh, .s7 => .s7 | .fh, .s8 => .s6
  -- Vertical flip (top ↔ bottom): (r, c) ↦ (2 - r, c)
  | .fv, .s0 => .s6 | .fv, .s1 => .s7 | .fv, .s2 => .s8
  | .fv, .s3 => .s3 | .fv, .s4 => .s4 | .fv, .s5 => .s5
  | .fv, .s6 => .s0 | .fv, .s7 => .s1 | .fv, .s8 => .s2
  -- Main diagonal transpose: (r, c) ↦ (c, r)
  | .fd1, .s0 => .s0 | .fd1, .s1 => .s3 | .fd1, .s2 => .s6
  | .fd1, .s3 => .s1 | .fd1, .s4 => .s4 | .fd1, .s5 => .s7
  | .fd1, .s6 => .s2 | .fd1, .s7 => .s5 | .fd1, .s8 => .s8
  -- Anti-diagonal transpose: (r, c) ↦ (2 - c, 2 - r)
  | .fd2, .s0 => .s8 | .fd2, .s1 => .s5 | .fd2, .s2 => .s2
  | .fd2, .s3 => .s7 | .fd2, .s4 => .s4 | .fd2, .s5 => .s1
  | .fd2, .s6 => .s6 | .fd2, .s7 => .s3 | .fd2, .s8 => .s0

/-- Group multiplication in `D4`, defined so `(g.mul h).actSq sq = g.actSq (h.actSq sq)`. -/
def mul (g h : D4) : D4 :=
  match g, h with
  | .e, x => x
  | x, .e => x
  | .r90,  .r90  => .r180 | .r90,  .r180 => .r270 | .r90,  .r270 => .e
  | .r90,  .fh   => .fd2  | .r90,  .fv   => .fd1  | .r90,  .fd1  => .fh   | .r90,  .fd2 => .fv
  | .r180, .r90  => .r270 | .r180, .r180 => .e    | .r180, .r270 => .r90
  | .r180, .fh   => .fv   | .r180, .fv   => .fh   | .r180, .fd1  => .fd2  | .r180, .fd2 => .fd1
  | .r270, .r90  => .e    | .r270, .r180 => .r90  | .r270, .r270 => .r180
  | .r270, .fh   => .fd1  | .r270, .fv   => .fd2  | .r270, .fd1  => .fv   | .r270, .fd2 => .fh
  | .fh,   .r90  => .fd1  | .fh,   .r180 => .fv   | .fh,   .r270 => .fd2
  | .fh,   .fh   => .e    | .fh,   .fv   => .r180 | .fh,   .fd1  => .r90  | .fh,   .fd2 => .r270
  | .fv,   .r90  => .fd2  | .fv,   .r180 => .fh   | .fv,   .r270 => .fd1
  | .fv,   .fh   => .r180 | .fv,   .fv   => .e    | .fv,   .fd1  => .r270 | .fv,   .fd2 => .r90
  | .fd1,  .r90  => .fv   | .fd1,  .r180 => .fd2  | .fd1,  .r270 => .fh
  | .fd1,  .fh   => .r270 | .fd1,  .fv   => .r90  | .fd1,  .fd1  => .e    | .fd1,  .fd2 => .r180
  | .fd2,  .r90  => .fh   | .fd2,  .r180 => .fd1  | .fd2,  .r270 => .fv
  | .fd2,  .fh   => .r90  | .fd2,  .fv   => .r270 | .fd2,  .fd1  => .r180 | .fd2,  .fd2 => .e

/-- Group inverse in `D4`. -/
def inv : D4 → D4
  | .e    => .e
  | .r90  => .r270
  | .r180 => .r180
  | .r270 => .r90
  | .fh   => .fh
  | .fv   => .fv
  | .fd1  => .fd1
  | .fd2  => .fd2

theorem mul_assoc (a b c : D4) : (a.mul b).mul c = a.mul (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem e_mul (a : D4) : D4.e.mul a = a := by
  cases a <;> rfl

theorem mul_e (a : D4) : a.mul D4.e = a := by
  cases a <;> rfl

theorem inv_mul_cancel (a : D4) : a.inv.mul a = .e := by
  cases a <;> rfl

theorem mul_inv_cancel (a : D4) : a.mul a.inv = .e := by
  cases a <;> rfl

theorem inv_inv (a : D4) : a.inv.inv = a := by
  cases a <;> rfl

theorem actSq_e (sq : Square) : D4.e.actSq sq = sq := rfl

theorem actSq_mul (g h : D4) (sq : Square) :
    (g.mul h).actSq sq = g.actSq (h.actSq sq) := by
  cases g <;> cases h <;> cases sq <;> rfl

theorem actSq_inv_left (g : D4) (sq : Square) :
    g.inv.actSq (g.actSq sq) = sq := by
  rw [← actSq_mul, inv_mul_cancel, actSq_e]

theorem actSq_inv_right (g : D4) (sq : Square) :
    g.actSq (g.inv.actSq sq) = sq := by
  rw [← actSq_mul, mul_inv_cancel, actSq_e]

/-- `D4` acts faithfully on `Square`: distinct elements induce distinct permutations. -/
theorem actSq_faithful (g h : D4) (heq : ∀ sq, g.actSq sq = h.actSq sq) : g = h := by
  have h0 := heq .s0
  have h1 := heq .s1
  cases g <;> cases h <;> simp [actSq] at h0 h1 <;> rfl

/-- `D4` is non-abelian (e.g., `r90 · fh ≠ fh · r90`). -/
theorem non_abelian : D4.r90.mul .fh ≠ D4.fh.mul .r90 := by
  decide

end D4

/-- The cyclic group `Z2` of order 2, representing player/color-swap symmetry. -/
inductive Z2 where
  | id | swap
  deriving DecidableEq, BEq, Repr

namespace Z2

def mul : Z2 → Z2 → Z2
  | .id, x => x
  | x, .id => x
  | .swap, .swap => .id

def inv (x : Z2) : Z2 := x

theorem mul_assoc (a b c : Z2) : (a.mul b).mul c = a.mul (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mul_comm (a b : Z2) : a.mul b = b.mul a := by
  cases a <;> cases b <;> rfl

theorem inv_mul_cancel (a : Z2) : a.inv.mul a = .id := by
  cases a <;> rfl

end Z2

end GameTheory
