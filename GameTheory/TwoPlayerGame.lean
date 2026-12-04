/-
# Abstract Two-Player Perfect-Information Games & Verified Winning Strategies

This module defines a reusable framework for two-player zero-sum perfect-information
games with symmetric rules (where `swap` flips player perspectives after each ply):

1. `SymmetricGame`: the abstract game interface (states, moves, legality, transitions,
   perspective swap, and win predicates).
2. `WinsIn G k s`: inductive proposition asserting that the current player has a
   winning strategy forcing victory from state `s` within at most `k` plies.
3. `GameSymmetry G Sym`: an invertible symmetry action on states and moves that
   commutes with `swap` and preserves legality, transitions, and win predicates.
4. `WinsIn.act`: **Symmetry Invariance Theorem** — winning strategies are preserved
   under every game symmetry!
5. `winsIn_of_checkNode`: **Generic Certificate Soundness Theorem** — verifies a
   single AND-OR proof-DAG node (one move for the current player, and every legal
   reply for the opponent either immediately loses or reduces via an explicit
   symmetry `g` to an already-proven child state).
-/

namespace GameTheory

/-- A two-player perfect-information game with symmetric rules, represented
from the perspective of the player currently to move. -/
structure SymmetricGame where
  State : Type
  Move : Type
  decEqState : DecidableEq State
  isLegal : State → Move → Bool
  applyMove : State → Move → State
  swap : State → State
  /-- True iff the player whose perspective this state represents has a winning configuration. -/
  hasCurrentWin : State → Bool
  /-- True iff the opponent has a winning configuration. -/
  hasOppWin : State → Bool
  /-- Complete enumerator of all legal moves from a state. -/
  allLegalMoves : State → List Move
  allLegalMoves_complete : ∀ s m, isLegal s m = true → m ∈ allLegalMoves s

attribute [instance] SymmetricGame.decEqState

/-- Resulting state (back in the first player's perspective) after playing `m` and receiving reply `m2`. -/
def SymmetricGame.afterReply (G : SymmetricGame) (s : G.State) (m m2 : G.Move) : G.State :=
  G.swap (G.applyMove (G.swap (G.applyMove s m)) m2)

/-- `WinsIn G k s` asserts that the current player to move has a winning strategy
from state `s` that guarantees victory within at most `k` plies (half-moves).

Priority rule for simultaneous winning lines (such as uncovering an opponent's
3-in-a-row in Gobblet Gobblers):
- After the current player moves to `s'`, if the opponent has a winning line
  (`hasOppWin s' = true`), the opponent wins immediately (so this move cannot win).
- After the opponent replies on `swap s'` leading back to `s'' = G.afterReply s m m2`,
  if the current player has a winning line (`hasCurrentWin s'' = true`), the current
  player wins immediately even if the opponent also completed a line.
  Otherwise (`hasCurrentWin s'' = false`), the opponent must NOT have won
  (`hasOppWin s'' = false`) and the current player must force a win in `k` plies. -/
inductive WinsIn (G : SymmetricGame) : Nat → G.State → Prop where
  | immediate {k : Nat} {s : G.State} (m : G.Move) :
      G.isLegal s m = true →
      G.hasOppWin (G.applyMove s m) = false →
      G.hasCurrentWin (G.applyMove s m) = true →
      WinsIn G (k + 1) s
  | step {k : Nat} {s : G.State} (m : G.Move) :
      G.isLegal s m = true →
      G.hasOppWin (G.applyMove s m) = false →
      (∀ m2 : G.Move, G.isLegal (G.swap (G.applyMove s m)) m2 = true →
        G.hasCurrentWin (G.afterReply s m m2) = false →
        G.hasOppWin (G.afterReply s m m2) = false) →
      (∀ m2 : G.Move, G.isLegal (G.swap (G.applyMove s m)) m2 = true →
        G.hasCurrentWin (G.afterReply s m m2) = false →
        WinsIn G k (G.afterReply s m m2)) →
      WinsIn G (k + 2) s

namespace WinsIn

/-- Monotonicity: a forced win in `k` plies is also a forced win in `k' ≥ k` plies. -/
theorem mono {G : SymmetricGame} {k k' : Nat} {s : G.State}
    (h : WinsIn G k s) (hle : k ≤ k') : WinsIn G k' s := by
  induction h generalizing k' with
  | @immediate k0 s m hleg hno hwin =>
    cases k' with
    | zero => omega
    | succ k' => exact WinsIn.immediate m hleg hno hwin
  | @step k0 s m hleg hno hnoOpp hnext ih =>
    match k' with
    | 0 => omega
    | 1 => omega
    | k' + 2 =>
      refine WinsIn.step m hleg hno hnoOpp ?_
      intro m2 hleg2 hncw
      exact ih m2 hleg2 hncw (by omega)

end WinsIn

/-- An invertible symmetry action of `Sym` on a `SymmetricGame`. -/
structure GameSymmetry (G : SymmetricGame) (Sym : Type) where
  inv : Sym → Sym
  actState : Sym → G.State → G.State
  actMove : Sym → G.Move → G.Move
  actState_inv_left : ∀ g s, actState (inv g) (actState g s) = s
  actState_inv_right : ∀ g s, actState g (actState (inv g) s) = s
  actMove_inv_left : ∀ g m, actMove (inv g) (actMove g m) = m
  actMove_inv_right : ∀ g m, actMove g (actMove (inv g) m) = m
  act_swap : ∀ g s, actState g (G.swap s) = G.swap (actState g s)
  act_isLegal : ∀ g s m, G.isLegal (actState g s) (actMove g m) = G.isLegal s m
  act_applyMove : ∀ g s m, G.applyMove (actState g s) (actMove g m) = actState g (G.applyMove s m)
  act_hasCurrentWin : ∀ g s, G.hasCurrentWin (actState g s) = G.hasCurrentWin s
  act_hasOppWin : ∀ g s, G.hasOppWin (actState g s) = G.hasOppWin s

/-- Pull a legal opponent reply on the symmetry-transformed state back by `inv g`. -/
private theorem pull_reply_legal {G : SymmetricGame} {Sym : Type} (S : GameSymmetry G Sym)
    (g : Sym) (s : G.State) (m m2 : G.Move)
    (hleg2 : G.isLegal (G.swap (G.applyMove (S.actState g s) (S.actMove g m))) m2 = true) :
    G.isLegal (G.swap (G.applyMove s m)) (S.actMove (S.inv g) m2) = true := by
  have h1 : G.isLegal
      (S.actState (S.inv g) (G.swap (G.applyMove (S.actState g s) (S.actMove g m))))
      (S.actMove (S.inv g) m2) = true := by
    rw [S.act_isLegal]; exact hleg2
  rw [S.act_applyMove, ← S.act_swap, S.actState_inv_left] at h1
  exact h1

/-- Two-ply equivariance: applying `m` then `m2` on `actState g s` equals acting by `g`
on the result of applying `m` then `actMove (inv g) m2` on `s`. -/
private theorem two_ply_equiv {G : SymmetricGame} {Sym : Type} (S : GameSymmetry G Sym)
    (g : Sym) (s : G.State) (m m2 : G.Move) :
    G.afterReply (S.actState g s) (S.actMove g m) m2 =
    S.actState g (G.afterReply s m (S.actMove (S.inv g) m2)) := by
  unfold SymmetricGame.afterReply
  rw [S.act_applyMove, ← S.act_swap]
  have hm2 : m2 = S.actMove g (S.actMove (S.inv g) m2) := (S.actMove_inv_right g m2).symm
  rw [hm2]
  rw [S.act_applyMove, ← S.act_swap, S.actMove_inv_right]

/-- **Symmetry Invariance Theorem**:
If the current player can force a win from `s` in `k` plies, then they can also
force a win from `actState g s` in `k` plies (for any symmetry `g`). -/
theorem WinsIn.act {G : SymmetricGame} {Sym : Type} (S : GameSymmetry G Sym)
    {k : Nat} {s : G.State} (g : Sym) (h : WinsIn G k s) :
    WinsIn G k (S.actState g s) := by
  induction h generalizing g with
  | @immediate k0 s m hleg hno hwin =>
    refine WinsIn.immediate (S.actMove g m) ?_ ?_ ?_
    · rw [S.act_isLegal]; exact hleg
    · rw [S.act_applyMove, S.act_hasOppWin]; exact hno
    · rw [S.act_applyMove, S.act_hasCurrentWin]; exact hwin
  | @step k0 s m hleg hno hnoOpp hnext ih =>
    refine WinsIn.step (S.actMove g m) ?_ ?_ ?_ ?_
    · rw [S.act_isLegal]; exact hleg
    · rw [S.act_applyMove, S.act_hasOppWin]; exact hno
    · intro m2 hleg2 hncw
      have hleg2' := pull_reply_legal S g s m m2 hleg2
      rw [two_ply_equiv S g s m m2, S.act_hasCurrentWin] at hncw
      rw [two_ply_equiv S g s m m2, S.act_hasOppWin]
      exact hnoOpp _ hleg2' hncw
    · intro m2 hleg2 hncw
      have hleg2' := pull_reply_legal S g s m m2 hleg2
      rw [two_ply_equiv S g s m m2, S.act_hasCurrentWin] at hncw
      rw [two_ply_equiv S g s m m2]
      exact ih _ hleg2' hncw g

/-- Corollary: if `actState g s = c` and `WinsIn G k c`, then `WinsIn G k s`. -/
theorem WinsIn.of_act_eq {G : SymmetricGame} {Sym : Type} (S : GameSymmetry G Sym)
    {k : Nat} {s c : G.State} (g : Sym) (heq : S.actState g s = c) (hc : WinsIn G k c) :
    WinsIn G k s := by
  have h1 := WinsIn.act S (S.inv g) hc
  rw [← heq, S.actState_inv_left] at h1
  exact h1

/-! ### Generic Verified Proof-DAG Certificate Checker -/

/-- Witness for how the winning player handles a specific opponent reply `m2`. -/
inductive ReplyWitness (Move Sym : Type) where
  /-- Current player wins immediately on the next ply with move `m3`. -/
  | mate1 (m3 : Move)
  /-- Applying symmetry `g` maps the resulting state to child node `idx` in the child table. -/
  | toChild (g : Sym) (idx : Nat)
  deriving Repr

/-- Boolean checker verifying that `m` is an immediate 1-ply win from `s`. -/
def checkMate1 (G : SymmetricGame) (s : G.State) (m : G.Move) : Bool :=
  G.isLegal s m &&
  !(G.hasOppWin (G.applyMove s m)) &&
  G.hasCurrentWin (G.applyMove s m)

theorem winsIn_of_checkMate1 {G : SymmetricGame} {k : Nat} {s : G.State} {m : G.Move}
    (h : checkMate1 G s m = true) : WinsIn G (k + 1) s := by
  simp only [checkMate1, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact WinsIn.immediate m h.1.1 h.1.2 h.2

/-- Verify a single opponent reply `m2` after the current player played `m` from `s`. -/
def checkReply {G : SymmetricGame} {Sym : Type} (S : GameSymmetry G Sym)
    (sAfterP1 : G.State) (childStates : List G.State)
    (witness : G.Move → ReplyWitness G.Move Sym) (m2 : G.Move) : Bool :=
  let s'' := G.swap (G.applyMove (G.swap sAfterP1) m2)
  if G.hasCurrentWin s'' then
    true
  else if G.hasOppWin s'' then
    false
  else
    match witness m2 with
    | .mate1 m3 => checkMate1 G s'' m3
    | .toChild g idx =>
      match childStates[idx]? with
      | some c => decide (S.actState g s'' = c)
      | none => false

/-- Verify an entire non-trivial winning strategy node `(s, m)` against ALL legal opponent replies. -/
def checkNode {G : SymmetricGame} {Sym : Type} (S : GameSymmetry G Sym)
    (s : G.State) (m : G.Move) (childStates : List G.State)
    (witness : G.Move → ReplyWitness G.Move Sym) : Bool :=
  if !G.isLegal s m then false
  else
    let s' := G.applyMove s m
    if G.hasOppWin s' then false
    else
      (G.allLegalMoves (G.swap s')).all (checkReply S s' childStates witness)

private theorem list_getElem?_mem {α : Type} {xs : List α} {idx : Nat} {c : α}
    (h : xs[idx]? = some c) : c ∈ xs := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons x xs ih =>
    cases idx with
    | zero => simp at h; rw [h]; exact List.Mem.head _
    | succ n => simp at h; exact List.Mem.tail _ (ih h)

/-- **Generic Certificate Soundness Theorem**:
If `checkNode S s m childStates witness = true` and every state in `childStates`
satisfies `WinsIn G (k + 1)`, then `WinsIn G (k + 3) s`. -/
theorem winsIn_of_checkNode {G : SymmetricGame} {Sym : Type} (S : GameSymmetry G Sym)
    {k : Nat} (s : G.State) (m : G.Move)
    (childStates : List G.State)
    (hChildren : ∀ c ∈ childStates, WinsIn G (k + 1) c)
    (witness : G.Move → ReplyWitness G.Move Sym)
    (hCheck : checkNode S s m childStates witness = true) :
    WinsIn G (k + 3) s := by
  unfold checkNode at hCheck
  cases hleg : G.isLegal s m
  · simp [hleg] at hCheck
  · simp only [hleg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCheck
    cases hno : G.hasOppWin (G.applyMove s m)
    · simp only [hno, Bool.false_eq_true, ↓reduceIte] at hCheck
      refine WinsIn.step m hleg hno ?_ ?_
      · intro m2 hleg2 hncw
        unfold SymmetricGame.afterReply at hncw ⊢
        have hmem := G.allLegalMoves_complete _ _ hleg2
        have hall := List.all_eq_true.mp hCheck m2 hmem
        unfold checkReply at hall
        dsimp only at hall
        rw [hncw] at hall
        simp only [Bool.false_eq_true, ↓reduceIte] at hall
        cases how : G.hasOppWin (G.swap (G.applyMove (G.swap (G.applyMove s m)) m2))
        · rfl
        · rw [how] at hall; simp at hall
      · intro m2 hleg2 hncw
        unfold SymmetricGame.afterReply at hncw ⊢
        have hmem := G.allLegalMoves_complete _ _ hleg2
        have hall := List.all_eq_true.mp hCheck m2 hmem
        unfold checkReply at hall
        dsimp only at hall
        rw [hncw] at hall
        simp only [Bool.false_eq_true, ↓reduceIte] at hall
        cases how : G.hasOppWin (G.swap (G.applyMove (G.swap (G.applyMove s m)) m2))
        · rw [how] at hall
          simp only [Bool.false_eq_true, ↓reduceIte] at hall
          cases hw : witness m2 with
          | mate1 m3 =>
            rw [hw] at hall
            exact winsIn_of_checkMate1 hall
          | toChild g idx =>
            rw [hw] at hall
            dsimp only at hall
            cases hget : childStates[idx]? with
            | none => rw [hget] at hall; simp at hall
            | some c =>
              rw [hget] at hall
              dsimp only at hall
              have heq : S.actState g (G.swap (G.applyMove (G.swap (G.applyMove s m)) m2)) = c :=
                of_decide_eq_true hall
              exact WinsIn.of_act_eq S g heq (hChildren c (list_getElem?_mem hget))
        · rw [how] at hall; simp at hall
    · simp [hno] at hCheck

/-! ### Balanced Binary Tree for Fast `O(log n)` Certificate Tables -/

/-- Bit-path index into a `BinTree`, avoiding arithmetic during kernel reduction. -/
inductive TreePath where
  | stop : TreePath
  | L (rest : TreePath) : TreePath
  | R (rest : TreePath) : TreePath
  deriving Repr, DecidableEq

/-- A binary tree of values supporting `O(log n)` structural lookup in Lean's kernel. -/
inductive BinTree (α : Type) where
  | empty : BinTree α
  | leaf (val : α) : BinTree α
  | node (left right : BinTree α) : BinTree α
  deriving Repr

/-- Lookup a value in a `BinTree` along a `TreePath`. -/
def BinTree.get {α : Type} : BinTree α → TreePath → Option α
  | .leaf v, .stop => some v
  | .node l _, .L p => l.get p
  | .node _ r, .R p => r.get p
  | _, _ => none

/-- Universal predicate over all values stored in a `BinTree`. -/
def BinTree.Forall {α : Type} (P : α → Prop) : BinTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.Forall P ∧ r.Forall P

/-- Boolean check over all values stored in a `BinTree`. -/
def BinTree.all {α : Type} (f : α → Bool) : BinTree α → Bool
  | .empty => true
  | .leaf v => f v
  | .node l r => l.all f && r.all f

theorem BinTree.forall_of_get {α : Type} {P : α → Prop} {t : BinTree α} {p : TreePath} {v : α}
    (hAll : t.Forall P) (hGet : t.get p = some v) : P v := by
  induction t generalizing p with
  | empty => cases p <;> simp [BinTree.get] at hGet
  | leaf x =>
    cases p with
    | stop => simp [BinTree.get] at hGet; subst hGet; exact hAll
    | L _ => simp [BinTree.get] at hGet
    | R _ => simp [BinTree.get] at hGet
  | node l r ihl ihr =>
    cases p with
    | stop => simp [BinTree.get] at hGet
    | L p' => exact ihl hAll.1 hGet
    | R p' => exact ihr hAll.2 hGet

theorem BinTree.forall_of_all {α : Type} {P : α → Prop} {f : α → Bool}
    (hf : ∀ x, f x = true → P x) {t : BinTree α} (h : t.all f = true) :
    t.Forall P := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v h
  | node l r ihl ihr =>
    simp only [BinTree.all, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩

/-! ### Generic Verified Defense Certificate Checker (Lower Bounds `¬ WinsIn`) -/

/-- No state has a forced win in 0 plies. -/
theorem not_winsIn_zero {G : SymmetricGame} {s : G.State} : ¬ WinsIn G 0 s := by
  intro h; cases h

/-- Symmetry invariance for non-winning states: if `actState g s = c` and `¬ WinsIn G k c`,
then `¬ WinsIn G k s`. -/
theorem not_winsIn_of_act_eq {G : SymmetricGame} {Sym : Type} (S : GameSymmetry G Sym)
    {k : Nat} {s c : G.State} (g : Sym) (heq : S.actState g s = c) (hc : ¬ WinsIn G k c) :
    ¬ WinsIn G k s := by
  intro hs
  have h1 := WinsIn.act S g hs
  rw [heq] at h1
  exact hc h1

/-- Boolean checker verifying that the current player has NO immediate 1-ply win from `s`. -/
def checkNoMate1 (G : SymmetricGame) (s : G.State) : Bool :=
  (G.allLegalMoves s).all (fun m => !(checkMate1 G s m))

theorem not_winsIn_one_of_checkNoMate1 {G : SymmetricGame} {s : G.State}
    (h : checkNoMate1 G s = true) : ¬ WinsIn G 1 s := by
  intro hw
  cases hw with
  | immediate m hleg hno hwin =>
    have hmem := G.allLegalMoves_complete s m hleg
    have hchk := List.all_eq_true.mp h m hmem
    simp [checkMate1, hleg, hno, hwin] at hchk

/-- Witness for how the defender (Player 2) refutes a specific attacker (Player 1) move `m1`. -/
inductive DefWitness (Move Sym : Type) where
  /-- Defender replies with `m2` and immediately completes a winning line (without giving P1 one). -/
  | oppWin (m2 : Move)
  /-- Defender replies with `m2`, then symmetry `g` maps the resulting state to `path` in the child tree. -/
  | toChild (m2 : Move) (g : Sym) (path : TreePath)
  deriving Repr

/-- Verify that a single attacker move `m1` from `s` cannot force a win in `k + 2` plies. -/
def checkDefMove {G : SymmetricGame} {Sym : Type} (S : GameSymmetry G Sym)
    (s : G.State) (childTree : BinTree G.State)
    (witness : G.Move → DefWitness G.Move Sym) (m1 : G.Move) : Bool :=
  let s' := G.applyMove s m1
  if G.hasOppWin s' then
    true
  else if G.hasCurrentWin s' then
    false
  else
    match witness m1 with
    | .oppWin m2 =>
      if !G.isLegal (G.swap s') m2 then false
      else
        let s'' := G.swap (G.applyMove (G.swap s') m2)
        !(G.hasCurrentWin s'') && G.hasOppWin s''
    | .toChild m2 g path =>
      if !G.isLegal (G.swap s') m2 then false
      else
        let s'' := G.swap (G.applyMove (G.swap s') m2)
        if G.hasCurrentWin s'' then false
        else
          match childTree.get path with
          | some c => decide (S.actState g s'' = c)
          | none => false

/-- Verify a defense node `s` against ALL legal attacker moves `m1`. -/
def checkDefNode {G : SymmetricGame} {Sym : Type} (S : GameSymmetry G Sym)
    (s : G.State) (childTree : BinTree G.State)
    (witness : G.Move → DefWitness G.Move Sym) : Bool :=
  (G.allLegalMoves s).all (checkDefMove S s childTree witness)

/-- **Generic Defense Certificate Soundness Theorem**:
If `checkDefNode S s childTree witness = true` and every state in `childTree`
satisfies `¬ WinsIn G k`, then `¬ WinsIn G (k + 2) s`. -/
theorem not_winsIn_of_checkDefNode {G : SymmetricGame} {Sym : Type} (S : GameSymmetry G Sym)
    {k : Nat} (s : G.State)
    (childTree : BinTree G.State)
    (hChildren : childTree.Forall (fun c => ¬ WinsIn G k c))
    (witness : G.Move → DefWitness G.Move Sym)
    (hCheck : checkDefNode S s childTree witness = true) :
    ¬ WinsIn G (k + 2) s := by
  intro hw
  cases hw with
  | immediate m1 hleg hno hwin =>
    have hmem := G.allLegalMoves_complete s m1 hleg
    have hall := List.all_eq_true.mp hCheck m1 hmem
    unfold checkDefMove at hall
    dsimp only at hall
    simp [hno, hwin] at hall
  | step m1 hleg hno hnoOpp hnext =>
    have hmem := G.allLegalMoves_complete s m1 hleg
    have hall := List.all_eq_true.mp hCheck m1 hmem
    unfold checkDefMove at hall
    dsimp only at hall
    rw [hno] at hall
    simp only [Bool.false_eq_true, ↓reduceIte] at hall
    cases hcw1 : G.hasCurrentWin (G.applyMove s m1)
    · rw [hcw1] at hall
      simp only [Bool.false_eq_true, ↓reduceIte] at hall
      cases hwit : witness m1 with
      | oppWin m2 =>
        rw [hwit] at hall
        dsimp only at hall
        cases hleg2 : G.isLegal (G.swap (G.applyMove s m1)) m2
        · simp [hleg2] at hall
        · simp only [hleg2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Bool.and_eq_true, Bool.not_eq_true'] at hall
          have hbad := hnoOpp m2 hleg2 hall.1
          exact absurd hbad (by simp [SymmetricGame.afterReply, hall.2])
      | toChild m2 g path =>
        rw [hwit] at hall
        dsimp only at hall
        cases hleg2 : G.isLegal (G.swap (G.applyMove s m1)) m2
        · simp [hleg2] at hall
        · simp only [hleg2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hall
          cases hcw2 : G.hasCurrentWin (G.swap (G.applyMove (G.swap (G.applyMove s m1)) m2))
          · rw [hcw2] at hall
            simp only [Bool.false_eq_true, ↓reduceIte] at hall
            cases hget : childTree.get path with
            | none => rw [hget] at hall; simp at hall
            | some c =>
              rw [hget] at hall
              dsimp only at hall
              have heq : S.actState g (G.swap (G.applyMove (G.swap (G.applyMove s m1)) m2)) = c :=
                of_decide_eq_true hall
              have hnotc := BinTree.forall_of_get hChildren hget
              have hnot := not_winsIn_of_act_eq S g heq hnotc
              exact hnot (hnext m2 hleg2 hcw2)
          · rw [hcw2] at hall; simp at hall
    · rw [hcw1] at hall; simp at hall

/-- Batch-verify a `BinTree` of states paired with a same-shaped `BinTree` of defense witnesses. -/
def checkDefTree {G : SymmetricGame} {Sym : Type} (S : GameSymmetry G Sym)
    (childTree : BinTree G.State) :
    BinTree G.State → BinTree (G.Move → DefWitness G.Move Sym) → Bool
  | .empty, .empty => true
  | .leaf s, .leaf w => checkDefNode S s childTree w
  | .node sl sr, .node wl wr => checkDefTree S childTree sl wl && checkDefTree S childTree sr wr
  | _, _ => false

/-- **Batch Defense Certificate Soundness Theorem**:
Verifies an entire `BinTree` of states against `childTree` in one boolean check, keeping the
state tree unprojected for `O(log n)` structural lookup by the next layer. -/
theorem not_winsIn_of_checkDefTree {G : SymmetricGame} {Sym : Type} (S : GameSymmetry G Sym)
    {k : Nat} (childTree : BinTree G.State)
    (hChildren : childTree.Forall (fun c => ¬ WinsIn G k c))
    (stateTree : BinTree G.State)
    (witTree : BinTree (G.Move → DefWitness G.Move Sym))
    (hCheck : checkDefTree S childTree stateTree witTree = true) :
    stateTree.Forall (fun c => ¬ WinsIn G (k + 2) c) := by
  induction stateTree generalizing witTree with
  | empty => trivial
  | leaf s =>
    cases witTree with
    | leaf w => exact not_winsIn_of_checkDefNode S s childTree hChildren w hCheck
    | empty => simp [checkDefTree] at hCheck
    | node _ _ => simp [checkDefTree] at hCheck
  | node sl sr ihl ihr =>
    cases witTree with
    | node wl wr =>
      simp only [checkDefTree, Bool.and_eq_true] at hCheck
      exact ⟨ihl wl hCheck.1, ihr wr hCheck.2⟩
    | empty => simp [checkDefTree] at hCheck
    | leaf _ => simp [checkDefTree] at hCheck

end GameTheory
