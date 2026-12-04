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
  cases g <;> cases b <;> simp only [actBoard, Board.countP1] <;> omega

private theorem lineOwned_rev (a b c : Cell) (o : Owner) :
    Board.lineOwned c b a o = Board.lineOwned a b c o := by
  simp only [Board.lineOwned, Bool.and_assoc]
  cases (a.topOwner == o) <;> cases (b.topOwner == o) <;> cases (c.topOwner == o) <;> rfl

/-- `D4` preserves visible 3-in-a-row winning configurations for either player. -/
theorem actBoard_hasWin (g : D4) (b : Board) (o : Owner) :
    (actBoard g b).hasWin o = b.hasWin o := by
  cases g <;> cases b <;> simp only [actBoard, Board.hasWin, lineOwned_rev] <;> ac_rfl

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

private theorem place_covered (sz : Size) (sq : Square) :
    ∃ g : D4, ∃ c ∈ canonicalOpenings, actMove g c = .place sz sq := by
  cases sq
  · exact ⟨.e,    .place sz .s0, by cases sz <;> simp [canonicalOpenings], rfl⟩
  · exact ⟨.e,    .place sz .s1, by cases sz <;> simp [canonicalOpenings], rfl⟩
  · exact ⟨.r90,  .place sz .s0, by cases sz <;> simp [canonicalOpenings], rfl⟩
  · exact ⟨.r270, .place sz .s1, by cases sz <;> simp [canonicalOpenings], rfl⟩
  · exact ⟨.e,    .place sz .s4, by cases sz <;> simp [canonicalOpenings], rfl⟩
  · exact ⟨.r90,  .place sz .s1, by cases sz <;> simp [canonicalOpenings], rfl⟩
  · exact ⟨.r270, .place sz .s0, by cases sz <;> simp [canonicalOpenings], rfl⟩
  · exact ⟨.r180, .place sz .s1, by cases sz <;> simp [canonicalOpenings], rfl⟩
  · exact ⟨.r180, .place sz .s0, by cases sz <;> simp [canonicalOpenings], rfl⟩

/-- Every legal opening move is `D4`-equivalent to one of the 9 canonical openings. -/
theorem opening_covered_by_canonical (m : Move) (h : isLegal initialBoard m = true) :
    ∃ g : D4, ∃ c ∈ canonicalOpenings, actMove g c = m := by
  cases m with
  | place sz sq => exact place_covered sz sq
  | slide f t =>
    cases f <;> simp [isLegal, initialBoard, Board.get, Cell.topOwner] at h
    all_goals exact absurd h.2.1 (by decide)

/-- The 9 canonical openings lie in pairwise distinct `D4`-orbits (none is equivalent to another). -/
theorem canonicalOpenings_distinct :
    ∀ c1 ∈ canonicalOpenings, ∀ c2 ∈ canonicalOpenings,
      ∀ g : D4, actMove g c1 = c2 → c1 = c2 := by
  intro c1 h1 c2 h2 g heq
  simp only [canonicalOpenings, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  cases g <;> simp [actMove, D4.actSq] at heq ⊢

/-! ### Winning-Line Hypergraph Automorphism Theorem (`|Aut(lines)| = 8`) -/

/-- Bitmask of a single square (`1 <<< idx`). -/
private def sqMask : Square → Nat
  | .s0 => 1   | .s1 => 2   | .s2 => 4
  | .s3 => 8   | .s4 => 16  | .s5 => 32
  | .s6 => 64  | .s7 => 128 | .s8 => 256

/-- The 8 winning lines of the 3×3 grid, represented as unordered triples. -/
def isWinTriple (a b c : Square) : Bool :=
  let m := sqMask a ||| sqMask b ||| sqMask c
  a != b && b != c && a != c &&
  (m == 7 || m == 56 || m == 448 || m == 73 || m == 146 || m == 292 || m == 273 || m == 84)

/-- A map `f : Square → Square` is a winning-line automorphism if it is injective
and maps every winning line to a winning line. -/
def IsLineAut (f : Square → Square) : Prop :=
  (∀ x y, f x = f y → x = y) ∧
  (∀ a b c, isWinTriple a b c = true → isWinTriple (f a) (f b) (f c) = true)

/-- Every `D4` element is a winning-line automorphism. -/
theorem d4_isLineAut (g : D4) : IsLineAut (D4.actSq g) := by
  constructor
  · intro x y h
    have h' := congrArg (D4.actSq g.inv) h
    simpa [D4.actSq_inv_left] using h'
  · intro a b c
    cases g <;> cases a <;> cases b <;> cases c <;> decide

/-- Every non-center square `c ≠ s4` has an explicit square `nonPartner c ≠ c`
that shares NO winning line with `c`. -/
private def nonPartner : Square → Square
  | .s0 => .s5 | .s1 => .s3 | .s2 => .s3
  | .s3 => .s1 | .s4 => .s4 | .s5 => .s0
  | .s6 => .s1 | .s7 => .s0 | .s8 => .s1

private theorem nonPartner_ne (c : Square) (hc : c ≠ .s4) : nonPartner c ≠ c := by
  cases c <;> first | contradiction | decide

private theorem nonPartner_no_line (c a : Square) (hc : c ≠ .s4) :
    isWinTriple (nonPartner c) c a = false := by
  cases c <;> cases a <;> first | contradiction | decide

/-- Opposite square across the center `s4`: any winning line through `s4` pairs `x` with `r180 · x`. -/
private theorem win_through_center (x y : Square) (h : isWinTriple x .s4 y = true) :
    y = D4.r180.actSq x := by
  revert h; cases x <;> cases y <;> decide

/-- Any two squares `a, b` uniquely determine the middle square `u` of a winning line `(a, u, b)`. -/
private theorem mid_sq_unique (a b u1 u2 : Square)
    (h1 : isWinTriple a u1 b = true) (h2 : isWinTriple a u2 b = true) : u1 = u2 := by
  revert h1 h2; cases a <;> cases b <;> cases u1 <;> cases u2 <;> decide

/-- Count occurrences of `y` in `xs`. -/
private def countSq (xs : List Square) (y : Square) : Nat :=
  xs.foldl (fun acc x => if x == y then acc + 1 else acc) 0

private theorem countSq_add_sum (xs : List Square) :
    countSq xs .s0 + countSq xs .s1 + countSq xs .s2 +
    countSq xs .s3 + countSq xs .s4 + countSq xs .s5 +
    countSq xs .s6 + countSq xs .s7 + countSq xs .s8 = xs.length := by
  have aux : ∀ (acc0 acc1 acc2 acc3 acc4 acc5 acc6 acc7 acc8 : Nat) (l : List Square),
      l.foldl (fun a x => if x == .s0 then a + 1 else a) acc0 +
      l.foldl (fun a x => if x == .s1 then a + 1 else a) acc1 +
      l.foldl (fun a x => if x == .s2 then a + 1 else a) acc2 +
      l.foldl (fun a x => if x == .s3 then a + 1 else a) acc3 +
      l.foldl (fun a x => if x == .s4 then a + 1 else a) acc4 +
      l.foldl (fun a x => if x == .s5 then a + 1 else a) acc5 +
      l.foldl (fun a x => if x == .s6 then a + 1 else a) acc6 +
      l.foldl (fun a x => if x == .s7 then a + 1 else a) acc7 +
      l.foldl (fun a x => if x == .s8 then a + 1 else a) acc8 =
      acc0 + acc1 + acc2 + acc3 + acc4 + acc5 + acc6 + acc7 + acc8 + l.length := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 l
    induction l generalizing a0 a1 a2 a3 a4 a5 a6 a7 a8 with
    | nil => simp
    | cons x xs ih =>
      cases x <;> simp only [List.foldl_cons, List.length_cons] <;>
        (rw [ih]; simp; omega)
  simpa [countSq] using aux 0 0 0 0 0 0 0 0 0 xs

private theorem countSq_map_le_one (f : Square → Square) (hinj : ∀ x y, f x = f y → x = y)
    (l : List Square) (hnd : l.Nodup) (y : Square) : countSq (l.map f) y ≤ 1 := by
  have aux : ∀ (acc : Nat) (xs : List Square), xs.Nodup →
      xs.foldl (fun a x => if f x == y then a + 1 else a) acc ≤ acc + 1 := by
    intro acc xs
    induction xs generalizing acc with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnod
      have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnod
      simp only [List.foldl_cons]
      by_cases hfx : f x = y
      · have hbeq : (f x == y) = true := by simp [hfx]
        rw [hbeq]
        simp only [↓reduceIte]
        have hzero : ∀ (k : Nat) (zs : List Square), (∀ z ∈ zs, z ≠ x) →
            zs.foldl (fun a z => if f z == y then a + 1 else a) k = k := by
          intro k zs hzs
          induction zs generalizing k with
          | nil => rfl
          | cons z zs' ihz =>
            have hzx : z ≠ x := hzs z (List.Mem.head _)
            have hne : (f z == y) = false := by
              cases h : (f z == y)
              · rfl
              · exfalso
                have hfzy : f z = y := eq_of_beq h
                exact hzx (hinj z x (hfzy.trans hfx.symm))
            simp only [List.foldl_cons, hne, Bool.false_eq_true, ↓reduceIte]
            exact ihz k (fun w hw => hzs w (List.Mem.tail _ hw))
        rw [hzero (acc + 1) xs (fun z hz hzx => hnot (hzx ▸ hz))]
        omega
      · have hbeq : (f x == y) = false := by
          cases h : (f x == y)
          · rfl
          · exfalso; exact hfx (eq_of_beq h)
        rw [hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih acc hnd'
  have hmap : ∀ (acc : Nat) (xs : List Square),
      (xs.map f).foldl (fun a x => if x == y then a + 1 else a) acc =
      xs.foldl (fun a x => if f x == y then a + 1 else a) acc := by
    intro acc xs
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons]
      exact ih _
  unfold countSq
  rw [hmap]
  exact aux 0 l hnd

private theorem exists_of_countSq_pos (f : Square → Square) (l : List Square) (y : Square)
    (hpos : 0 < countSq (l.map f) y) : ∃ x, f x = y := by
  have aux : ∀ (acc : Nat) (xs : List Square),
      acc < (xs.map f).foldl (fun a x => if x == y then a + 1 else a) acc → ∃ x, f x = y := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons]
      by_cases hfx : f x = y
      · intro _; exact ⟨x, hfx⟩
      · have hbeq : (f x == y) = false := by
          cases h : (f x == y)
          · rfl
          · exfalso; exact hfx (eq_of_beq h)
        rw [hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih acc
  exact aux 0 l hpos

/-- Pigeonhole on `Square`: any injective `f : Square → Square` is surjective. -/
private theorem sq_surj_of_inj (f : Square → Square) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ y : Square, ∃ x : Square, f x = y := by
  have hnd : Square.all.Nodup := by decide
  have hle := fun y => countSq_map_le_one f hinj Square.all hnd y
  have hsum := countSq_add_sum (Square.all.map f)
  have hlen : (Square.all.map f).length = 9 := rfl
  rw [hlen] at hsum
  have h0 := hle .s0; have h1 := hle .s1; have h2 := hle .s2
  have h3 := hle .s3; have h4 := hle .s4; have h5 := hle .s5
  have h6 := hle .s6; have h7 := hle .s7; have h8 := hle .s8
  intro y
  apply exists_of_countSq_pos f Square.all y
  cases y <;> omega

/-- **Hypergraph Automorphism Classification Theorem**:
Every winning-line automorphism of the 3×3 board is uniquely an element of `D4`.
Proof outline:
1. `f` is bijective on the 9-element set `Square` (pigeonhole).
2. `f s4 = s4` because `s4` shares a winning line with every other square, whereas
   every `c ≠ s4` has a `nonPartner c` sharing no winning line with `c`.
3. Every opposite pair through `s4` satisfies `f (r180 · x) = r180 · (f x)`.
4. `(f s0, f s2)` must be adjacent corners (only 8 ordered pairs), uniquely fixing `g ∈ D4`. -/
theorem lineAut_eq_d4 (f : Square → Square) (hf : IsLineAut f) :
    ∃ g : D4, ∀ sq, f sq = g.actSq sq := by
  rcases hf with ⟨hinj, hwin⟩
  have hsurj := sq_surj_of_inj f hinj
  -- Step 2: f s4 = s4
  have hs4 : f .s4 = .s4 := by
    by_cases hc : f .s4 = .s4
    · exact hc
    · exfalso
      obtain ⟨x, hx⟩ := hsurj (nonPartner (f .s4))
      have hx4 : x ≠ .s4 := fun h => by
        subst h; exact nonPartner_ne (f .s4) hc hx.symm
      have hline : isWinTriple x .s4 (D4.r180.actSq x) = true := by
        revert hx4; cases x <;> decide
      have hline' := hwin x .s4 (D4.r180.actSq x) hline
      rw [hx, nonPartner_no_line (f .s4) (f (D4.r180.actSq x)) hc] at hline'
      cases hline'
  -- Step 3: Opposite pairs across s4
  have h012 := hwin .s0 .s1 .s2 rfl
  have h345 := hwin .s3 .s4 .s5 rfl
  have h036 := hwin .s0 .s3 .s6 rfl
  have h147 := hwin .s1 .s4 .s7 rfl
  have h048 := hwin .s0 .s4 .s8 rfl
  have h246 := hwin .s2 .s4 .s6 rfl
  rw [hs4] at h345 h147 h048 h246
  have hs8 : f .s8 = D4.r180.actSq (f .s0) := win_through_center _ _ h048
  have hs6 : f .s6 = D4.r180.actSq (f .s2) := win_through_center _ _ h246
  have hs7 : f .s7 = D4.r180.actSq (f .s1) := win_through_center _ _ h147
  have hs5 : f .s5 = D4.r180.actSq (f .s3) := win_through_center _ _ h345
  -- Step 4: (f s0, f s2) must be adjacent corners — determine g ∈ D4!
  have hne : ∀ x y : Square, x ≠ y → f x ≠ f y := fun x y hxy hfeq => hxy (hinj x y hfeq)
  let matchCorners : Square → Square → Option D4
    | .s0, .s2 => some .e    | .s2, .s8 => some .r90
    | .s8, .s6 => some .r180 | .s6, .s0 => some .r270
    | .s2, .s0 => some .fh   | .s6, .s8 => some .fv
    | .s0, .s6 => some .fd1  | .s8, .s2 => some .fd2
    | _, _     => none
  let hasNonCenterMid (a b : Square) : Bool :=
    Square.all.any fun u => u != .s4 && isWinTriple a u b
  have hmid : ∀ a b u : Square, u ≠ .s4 → isWinTriple a u b = true → hasNonCenterMid a b = true := by
    intro a b u hu hw
    simp only [hasNonCenterMid, List.any_eq_true]
    refine ⟨u, Square.mem_all u, ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact ⟨hu, hw⟩
  have hmatch : ∀ a b : Square, a ≠ .s4 → b ≠ .s4 → a ≠ b →
      hasNonCenterMid a b = true → hasNonCenterMid a (D4.r180.actSq b) = true →
      match matchCorners a b with
      | some g => a = g.actSq .s0 ∧ b = g.actSq .s2
      | none => False := by
    intro a b; cases a <;> cases b <;> decide
  rw [hs6] at h036
  have hmc := hmatch (f .s0) (f .s2)
    (by rw [← hs4]; exact hne _ _ (by decide))
    (by rw [← hs4]; exact hne _ _ (by decide))
    (hne _ _ (by decide))
    (hmid _ _ (f .s1) (by rw [← hs4]; exact hne _ _ (by decide)) h012)
    (hmid _ _ (f .s3) (by rw [← hs4]; exact hne _ _ (by decide)) h036)
  cases hopt : matchCorners (f .s0) (f .s2) with
  | none => rw [hopt] at hmc; exact False.elim hmc
  | some g =>
    rw [hopt] at hmc
    rcases hmc with ⟨hg0, hg2⟩
    have h1 : f .s1 = g.actSq .s1 := by
      rw [hg0, hg2] at h012
      exact mid_sq_unique _ _ _ _ h012 ((d4_isLineAut g).2 .s0 .s1 .s2 rfl)
    have h3 : f .s3 = g.actSq .s3 := by
      rw [hg0, hg2] at h036
      have hg3 : isWinTriple (g.actSq .s0) (g.actSq .s3) (D4.r180.actSq (g.actSq .s2)) = true := by
        cases g <;> decide
      exact mid_sq_unique _ _ _ _ h036 hg3
    refine ⟨g, fun sq => ?_⟩
    cases sq
    · exact hg0
    · exact h1
    · exact hg2
    · exact h3
    · rw [hs4]; cases g <;> rfl
    · rw [hs5, h3]; cases g <;> rfl
    · rw [hs6, hg2]; cases g <;> rfl
    · rw [hs7, h1]; cases g <;> rfl
    · rw [hs8, hg0]; cases g <;> rfl

end Games.GobbletGobblers
