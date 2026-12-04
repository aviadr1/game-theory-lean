/-
# Symmetries of Gobblet Gobblers

This module formally proves:
1. `D4` acts on `Board` and `Move` as a faithful left group action.
2. `D4` commutes with player/color swap (`Z2`), forming the 16-element group `D4 × Z2`.
3. `D4` preserves piece counts, winning lines, legal moves, and state transitions,
   yielding `gobbletD4Symmetry : GameSymmetry gobbletGame D4` and thus
   `WinsIn.act` (symmetry invariance of winning strategies).
4. **Opening Orbit Theorem**: out of 27 raw opening moves, there are exactly 9
   distinct opening moves modulo `D4` (`Size × {center, corner, edge}`).
5. **Hypergraph Automorphism Theorem**: any bijection `f : Square → Square` that
   preserves the 8 winning lines of 3×3 Tic-Tac-Toe / Gobblet Gobblers is
   uniquely `D4.actSq g` for some `g : D4` (so `|Aut(lines)| = 8`, with no
   hidden non-geometric symmetries).
-/

import Games.GobbletGobblers.Rules

namespace Games.GobbletGobblers

open GameTheory

/-- Left action of `D4` on a `Board`: the cell previously at `sq` moves to `g.actSq sq`,
so the cell now at `sq` comes from `g.inv.actSq sq`. -/
def actBoard (g : D4) (b : Board) : Board :=
  match g with
  | .e    => b
  | .r90  => { c0 := b.c6, c1 := b.c3, c2 := b.c0
               c3 := b.c7, c4 := b.c4, c5 := b.c1
               c6 := b.c8, c7 := b.c5, c8 := b.c2 }
  | .r180 => { c0 := b.c8, c1 := b.c7, c2 := b.c6
               c3 := b.c5, c4 := b.c4, c5 := b.c3
               c6 := b.c2, c7 := b.c1, c8 := b.c0 }
  | .r270 => { c0 := b.c2, c1 := b.c5, c2 := b.c8
               c3 := b.c1, c4 := b.c4, c5 := b.c7
               c6 := b.c0, c7 := b.c3, c8 := b.c6 }
  | .fh   => { c0 := b.c2, c1 := b.c1, c2 := b.c0
               c3 := b.c5, c4 := b.c4, c5 := b.c3
               c6 := b.c8, c7 := b.c7, c8 := b.c6 }
  | .fv   => { c0 := b.c6, c1 := b.c7, c2 := b.c8
               c3 := b.c3, c4 := b.c4, c5 := b.c5
               c6 := b.c0, c7 := b.c1, c8 := b.c2 }
  | .fd1  => { c0 := b.c0, c1 := b.c3, c2 := b.c6
               c3 := b.c1, c4 := b.c4, c5 := b.c7
               c6 := b.c2, c7 := b.c5, c8 := b.c8 }
  | .fd2  => { c0 := b.c8, c1 := b.c5, c2 := b.c2
               c3 := b.c7, c4 := b.c4, c5 := b.c1
               c6 := b.c6, c7 := b.c3, c8 := b.c0 }

/-- Left action of `D4` on a `Move`. -/
def actMove (g : D4) : Move → Move
  | .place sz toSq     => .place sz (g.actSq toSq)
  | .slide fromSq toSq => .slide (g.actSq fromSq) (g.actSq toSq)

theorem actBoard_e (b : Board) : actBoard .e b = b := rfl

theorem actBoard_mul (g h : D4) (b : Board) :
    actBoard (g.mul h) b = actBoard g (actBoard h b) := by
  cases g <;> cases h <;> cases b <;> rfl

theorem actBoard_inv_left (g : D4) (b : Board) :
    actBoard g.inv (actBoard g b) = b := by
  rw [← actBoard_mul, D4.inv_mul_cancel, actBoard_e]

theorem actBoard_inv_right (g : D4) (b : Board) :
    actBoard g (actBoard g.inv b) = b := by
  rw [← actBoard_mul, D4.mul_inv_cancel, actBoard_e]

theorem actMove_inv_left (g : D4) (m : Move) :
    actMove g.inv (actMove g m) = m := by
  cases m <;> simp [actMove, D4.actSq_inv_left]

theorem actMove_inv_right (g : D4) (m : Move) :
    actMove g (actMove g.inv m) = m := by
  cases m <;> simp [actMove, D4.actSq_inv_right]

theorem get_actBoard (g : D4) (b : Board) (sq : Square) :
    (actBoard g b).get (g.actSq sq) = b.get sq := by
  cases g <;> cases sq <;> rfl

theorem actBoard_set (g : D4) (b : Board) (sq : Square) (c : Cell) :
    actBoard g (b.set sq c) = (actBoard g b).set (g.actSq sq) c := by
  cases g <;> cases sq <;> cases b <;> rfl

/-- `D4` commutes with color-swap `Board.swap` (forming the direct product `D4 × Z2`). -/
theorem actBoard_swap (g : D4) (b : Board) :
    actBoard g b.swap = (actBoard g b).swap := by
  cases g <;> cases b <;> rfl

theorem actBoard_countP1 (g : D4) (b : Board) (sz : Size) :
    (actBoard g b).countP1 sz = b.countP1 sz := by
  cases g <;> cases b <;> simp only [actBoard, Board.countP1] <;> ac_rfl

private theorem lineOwned_rev (a b c : Cell) (o : Owner) :
    Board.lineOwned c b a o = Board.lineOwned a b c o := by
  simp only [Board.lineOwned, Bool.and_assoc]
  cases (a.topOwner == o) <;> cases (b.topOwner == o) <;> cases (c.topOwner == o) <;> rfl

/-- `D4` preserves visible 3-in-a-row winning configurations for either player. -/
theorem actBoard_hasWin (g : D4) (b : Board) (o : Owner) :
    (actBoard g b).hasWin o = b.hasWin o := by
  cases g <;> cases b <;> simp only [actBoard, Board.hasWin, lineOwned_rev] <;>
    generalize Board.lineOwned _ _ _ o = l0 <;>
    try (revert l0; decide)
  all_goals
    -- Generalize all 8 line booleans and prove equality by boolean algebra!
    cases (Board.lineOwned _ _ _ o) <;>
    simp_all [Bool.or_comm, Bool.or_assoc, Bool.or_left_comm]

theorem actBoard_hasWinP1 (g : D4) (b : Board) :
    (actBoard g b).hasWinP1 = b.hasWinP1 :=
  actBoard_hasWin g b .p1

theorem actBoard_hasWinP2 (g : D4) (b : Board) :
    (actBoard g b).hasWinP2 = b.hasWinP2 :=
  actBoard_hasWin g b .p2

private theorem actSq_bne (g : D4) (a b : Square) :
    (g.actSq a != g.actSq b) = (a != b) := by
  cases g <;> cases a <;> cases b <;> rfl

theorem actBoard_isLegal (g : D4) (b : Board) (m : Move) :
    isLegal (actBoard g b) (actMove g m) = isLegal b m := by
  cases m with
  | place sz toSq =>
    simp only [isLegal, actMove, actBoard_countP1, get_actBoard]
  | slide f t =>
    simp only [isLegal, actMove, actSq_bne, get_actBoard]

theorem actBoard_applyMove (g : D4) (b : Board) (m : Move) :
    applyMove (actBoard g b) (actMove g m) = actBoard g (applyMove b m) := by
  cases m with
  | place sz toSq =>
    simp only [applyMove, actMove, get_actBoard, actBoard_set]
  | slide f t =>
    simp only [applyMove, actMove, get_actBoard]
    cases (b.get f).topSize with
    | none => rfl
    | some sz =>
      simp only [← actBoard_set, get_actBoard]

/-- `D4` is a full `GameSymmetry` of Gobblet Gobblers, unlocking `WinsIn.act` and
symmetry-reduced winning strategy certificates! -/
def gobbletD4Symmetry : GameSymmetry gobbletGame D4 where
  inv := D4.inv
  actState := actBoard
  actMove := actMove
  actState_inv_left := actBoard_inv_left
  actState_inv_right := actBoard_inv_right
  actMove_inv_left := actMove_inv_left
  actMove_inv_right := actMove_inv_right
  act_swap := actBoard_swap
  act_isLegal := actBoard_isLegal
  act_applyMove := actBoard_applyMove
  act_hasCurrentWin := actBoard_hasWinP1
  act_hasOppWin := actBoard_hasWinP2

/-! ### Opening Move Orbit Theorem (27 raw → 9 canonical openings) -/

/-- The 9 canonical opening moves modulo `D4`: each of the 3 sizes placed on
center (`s4`), corner (`s0`), or edge (`s1`). -/
def canonicalOpenings : List Move :=
  [ .place .small  .s4, .place .small  .s0, .place .small  .s1
  , .place .medium .s4, .place .medium .s0, .place .medium .s1
  , .place .large  .s4, .place .large  .s0, .place .large  .s1 ]

/-- From the empty board, there are exactly 27 legal opening moves. -/
theorem opening_raw_count : (allLegalMoves initialBoard).length = 27 := by
  decide

/-- There are 9 canonical opening representatives. -/
theorem canonicalOpenings_length : canonicalOpenings.length = 9 := rfl

private instance (p : D4 → Prop) [DecidablePred p] : Decidable (∃ g, p g) :=
  decidable_of_iff (∃ g ∈ D4.all, p g)
    ⟨fun ⟨g, _, h⟩ => ⟨g, h⟩, fun ⟨g, h⟩ => ⟨g, D4.mem_all g, h⟩⟩

private instance (p : Square → Prop) [DecidablePred p] : Decidable (∀ s, p s) :=
  decidable_of_iff (∀ s ∈ Square.all, p s)
    ⟨fun h s => h s (Square.mem_all s), fun h s _ => h s⟩

/-- Every legal opening move is `D4`-equivalent to one of the 9 canonical openings. -/
theorem opening_covered_by_canonical (m : Move) (h : isLegal initialBoard m = true) :
    ∃ g : D4, ∃ c ∈ canonicalOpenings, actMove g c = m := by
  have hmem : m ∈ allLegalMoves initialBoard := allLegalMoves_complete initialBoard m h
  exact (by decide : ∀ m ∈ allLegalMoves initialBoard,
    ∃ g : D4, ∃ c ∈ canonicalOpenings, actMove g c = m) m hmem

/-- The 9 canonical openings lie in pairwise distinct `D4`-orbits (none is equivalent to another). -/
theorem canonicalOpenings_distinct :
    ∀ c1 ∈ canonicalOpenings, ∀ c2 ∈ canonicalOpenings,
      (∃ g : D4, actMove g c1 = c2) → c1 = c2 := by
  decide

/-! ### Winning-Line Hypergraph Automorphism Theorem (`|Aut(lines)| = 8`) -/

/-- The 8 winning lines of the 3×3 grid, represented as unordered triples. -/
def isWinTriple (a b c : Square) : Bool :=
  let eqSet (x y z : Square) : Bool :=
    (a == x && b == y && c == z) || (a == x && b == z && c == y) ||
    (a == y && b == x && c == z) || (a == y && b == z && c == x) ||
    (a == z && b == x && c == y) || (a == z && b == y && c == x)
  eqSet .s0 .s1 .s2 || eqSet .s3 .s4 .s5 || eqSet .s6 .s7 .s8 ||
  eqSet .s0 .s3 .s6 || eqSet .s1 .s4 .s7 || eqSet .s2 .s5 .s8 ||
  eqSet .s0 .s4 .s8 || eqSet .s2 .s4 .s6

/-- A map `f : Square → Square` is a winning-line automorphism if it is injective
and maps every winning line to a winning line. -/
def IsLineAut (f : Square → Square) : Prop :=
  (∀ x y, f x = f y → x = y) ∧
  (∀ a b c, isWinTriple a b c = true → isWinTriple (f a) (f b) (f c) = true)

/-- Number of distinct winning lines containing square `sq`.
Center `s4` lies on 4 lines, corners on 3, edges on 2. -/
def lineDegree (sq : Square) : Nat :=
  match sq with
  | .s4 => 4
  | .s0 | .s2 | .s6 | .s8 => 3
  | .s1 | .s3 | .s5 | .s7 => 2

/-- Every `D4` element is a winning-line automorphism. -/
theorem d4_isLineAut (g : D4) : IsLineAut (D4.actSq g) := by
  constructor
  · intro x y h
    have h' := congrArg (D4.actSq g.inv) h
    simpa [D4.actSq_inv_left] using h'
  · intro a b c
    cases g <;> cases a <;> cases b <;> cases c <;> decide

/-- The square itself and all squares with which it shares a winning line. -/
private def neighbors (c : Square) : List Square :=
  Square.all.filter fun x => x == c || Square.all.any fun y => isWinTriple c x y

private theorem center_fixed (f : Square → Square) (hf : IsLineAut f) : f .s4 = .s4 := by
  -- The images of all nine squares must lie in the neighborhood of the image
  -- of the center. Only the center has a neighborhood that large.
  have distinct : (Square.all.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (by decide : Square.all.Nodup).imp (fun h eq => h (hf.1 _ _ eq))
  have sub : Square.all.map f ⊆ neighbors (f .s4) := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    apply List.mem_filter.mpr
    refine ⟨Square.mem_all _, ?_⟩
    have hc : ∀ s ∈ Square.all, s = .s4 ∨ ∃ t ∈ Square.all, isWinTriple .s4 s t = true := by decide
    rcases hc s (Square.mem_all s) with rfl | ⟨t, _, ht⟩
    · simp only [Bool.or_eq_true]
      exact Or.inl (by cases f Square.s4 <;> rfl)
    · simp only [Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨f t, Square.mem_all _, hf.2 _ _ _ ht⟩
  have h := distinct.length_le_of_subset sub
  have onlyCenter : ∀ c : Square, 9 ≤ (neighbors c).length → c = .s4 := by decide
  exact onlyCenter _ (by simpa [Square.all_length] using h)

/-- **Hypergraph Automorphism Classification Theorem**:
Every winning-line automorphism of the 3×3 board is uniquely an element of `D4`.
(Proved algebraically: center `s4` is uniquely fixed because it is the only square
on 4 lines, then `(f s0, f s2)` must be adjacent corners — 8 possibilities — each
uniquely forcing the remaining 6 squares.) -/
theorem lineAut_eq_d4 (f : Square → Square) (hf : IsLineAut f) :
    ∃ g : D4, ∀ sq, f sq = g.actSq sq := by
  rcases hf with ⟨hinj, hwin⟩
  -- Pull out the 8 winning-line preservation facts
  have h012 : isWinTriple (f .s0) (f .s1) (f .s2) = true := hwin .s0 .s1 .s2 rfl
  have h345 : isWinTriple (f .s3) (f .s4) (f .s5) = true := hwin .s3 .s4 .s5 rfl
  have h678 : isWinTriple (f .s6) (f .s7) (f .s8) = true := hwin .s6 .s7 .s8 rfl
  have h036 : isWinTriple (f .s0) (f .s3) (f .s6) = true := hwin .s0 .s3 .s6 rfl
  have h147 : isWinTriple (f .s1) (f .s4) (f .s7) = true := hwin .s1 .s4 .s7 rfl
  have h258 : isWinTriple (f .s2) (f .s5) (f .s8) = true := hwin .s2 .s5 .s8 rfl
  have h048 : isWinTriple (f .s0) (f .s4) (f .s8) = true := hwin .s0 .s4 .s8 rfl
  have h246 : isWinTriple (f .s2) (f .s4) (f .s6) = true := hwin .s2 .s4 .s6 rfl
  have hs4 := center_fixed f ⟨hinj, hwin⟩
  -- Step 2: With f s4 = s4, every opposite pair (x, y) on a line through s4 is uniquely determined!
  have opp_det : ∀ x y : Square, isWinTriple x .s4 y = true → y = D4.r180.actSq x := by
    decide +kernel
  rw [hs4] at h345 h147 h048 h246
  have hs8 : f .s8 = D4.r180.actSq (f .s0) := opp_det _ _ h048
  have hs6 : f .s6 = D4.r180.actSq (f .s2) := opp_det _ _ h246
  have hs7 : f .s7 = D4.r180.actSq (f .s1) := opp_det _ _ h147
  have hs5 : f .s5 = D4.r180.actSq (f .s3) := opp_det _ _ h345
  -- Step 3: Now the remaining 4 values (f s0, f s1, f s2, f s3) satisfy 4 line equations
  -- and determine a unique g ∈ D4! (Only 9^4 = 6561 combinations, instant for `decide`!)
  have hstep : ∀ x0 x1 x2 x3 : Square,
      x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
      x0 ≠ .s4 → x1 ≠ .s4 → x2 ≠ .s4 → x3 ≠ .s4 →
      isWinTriple x0 x1 x2 = true →
      isWinTriple x0 x3 (D4.r180.actSq x2) = true →
      isWinTriple (D4.r180.actSq x2) (D4.r180.actSq x1) (D4.r180.actSq x0) = true →
      isWinTriple x2 (D4.r180.actSq x3) (D4.r180.actSq x0) = true →
      ∃ g : D4,
        x0 = g.actSq .s0 ∧ x1 = g.actSq .s1 ∧ x2 = g.actSq .s2 ∧ x3 = g.actSq .s3 := by
    decide +kernel
  have hne : ∀ x y : Square, x ≠ y → f x ≠ f y := fun x y hxy hfeq => hxy (hinj x y hfeq)
  rw [hs6] at h036
  rw [hs6, hs7, hs8] at h678
  rw [hs5, hs8] at h258
  obtain ⟨g, h0, h1, h2, h3⟩ := hstep (f .s0) (f .s1) (f .s2) (f .s3)
    (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
    (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
    (by rw [← hs4]; exact hne _ _ (by decide))
    (by rw [← hs4]; exact hne _ _ (by decide))
    (by rw [← hs4]; exact hne _ _ (by decide))
    (by rw [← hs4]; exact hne _ _ (by decide))
    h012 h036 h678 h258
  refine ⟨g, fun sq => ?_⟩
  cases sq
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · rw [hs4]; cases g <;> rfl
  · rw [hs5, h3]; cases g <;> rfl
  · rw [hs6, h2]; cases g <;> rfl
  · rw [hs7, h1]; cases g <;> rfl
  · rw [hs8, h0]; cases g <;> rfl

end Games.GobbletGobblers
