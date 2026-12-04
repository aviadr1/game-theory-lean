import Problems.MNK.TicTacToeDraw
import Lean

/-! A proof-producing search. At each position we emit one of three small proof
terms. The kernel checks the result at leaves, legality at our choices and
coverage of the *entire* successor list at the opponent's choices. -/
namespace Solutions.MNK.TicTacToeDraw

open GameTheory Games.MNK

private def goal (p : Player) (v : Int) : Bool :=
  match p with
  | .first => decide (0 ≤ v)
  | .second => decide (v ≤ 0)

private abbrev Safe (p : Player) (s : Pos) := ticTacToe.Forces p (fun v => goal p v = true) s

private theorem leaf (p : Player) (s : Pos)
    (ok : (ticTacToe.result s).any (goal p) = true) : Safe p s := by
  cases h : ticTacToe.result s with
  | none => simp [h] at ok
  | some v => exact .terminal h (by simpa [h] using ok)

private theorem choose (p : Player) (s t : Pos)
    (ok : decide (ticTacToe.result s = none ∧ ticTacToe.turn s = p ∧ t ∈ Games.MNK.moves s) = true)
    (child : Safe p t) : Safe p s :=
  let ⟨playing, turn, legal⟩ := of_decide_eq_true ok
  .choose playing turn legal child

private def Replies (p : Player) : List Pos → Prop
  | [] => True
  | s :: ss => Safe p s ∧ Replies p ss

private theorem consReply (p : Player) (s : Pos) (ss : List Pos)
    (child : Safe p s) (rest : Replies p ss) : Replies p (s :: ss) := ⟨child, rest⟩

private theorem everyReply (p : Player) (ss : List Pos) (h : Replies p ss) :
    ∀ t ∈ ss, Safe p t := by
  induction ss with
  | nil => simp
  | cons s ss ih => exact List.forall_mem_cons.mpr ⟨h.1, ih h.2⟩

private theorem defend (p : Player) (s : Pos)
    (ok : decide (ticTacToe.result s = none ∧ ticTacToe.turn s ≠ p ∧ ticTacToe.moves s ≠ []) = true)
    (children : Replies p (ticTacToe.moves s)) : Safe p s :=
  let ⟨playing, turn, hasMove⟩ := of_decide_eq_true ok
  .opponent playing turn hasMove (everyReply _ _ children)

open Lean

private meta instance : ToExpr Player where
  toTypeExpr := mkConst ``Player
  toExpr
    | .first => mkConst ``Player.first
    | .second => mkConst ``Player.second

/-- Each local boolean check must reduce to true for this proof to typecheck. -/
private meta def checked : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (toExpr true)

private meta def certificate (p : Player) : Nat → Pos → Option Expr
  | 0, _ => none
  | fuel + 1, s => do
    let player := toExpr p
    let pos := toExpr s
    if let some v := ticTacToe.result s then
      guard (goal p v)
      return mkApp3 (mkConst ``leaf) player pos checked
    let moves : List Pos := ticTacToe.moves s
    if ticTacToe.turn s = p then
      moves.findSome? fun t => do
        let child ← certificate p fuel t
        return mkApp5 (mkConst ``choose) player pos (toExpr t) checked child
    else
      guard (!moves.isEmpty)
      let proofs ← moves.mapM (certificate p fuel)
      let (_, children) := (moves.zip proofs).foldr (fun (t, child) (ts, rest) =>
        (t :: ts, mkApp5 (mkConst ``consReply) player (toExpr t) (toExpr ts) child rest))
        (([] : List Pos), mkConst ``True.intro)
      return mkApp4 (mkConst ``defend) player pos checked children

open Elab Term in
private meta def proveSafe (p : Player) : TermElabM Expr := do
  let some proof := certificate p 10 ticTacToe.start | throwError "no non-losing strategy found"
  return proof

open Elab Term in
elab "firstDrawCertificate" : term => proveSafe .first
open Elab Term in
elab "secondDrawCertificate" : term => proveSafe .second

set_option maxHeartbeats 6000000 in
private theorem xSafe : Safe .first ticTacToe.start := firstDrawCertificate

set_option maxHeartbeats 6000000 in
private theorem oSafe : Safe .second ticTacToe.start := secondDrawCertificate

theorem proof : Problems.MNK.TicTacToeDraw.statement :=
  ⟨xSafe.mono (fun _ h => of_decide_eq_true h), oSafe.mono (fun _ h => of_decide_eq_true h)⟩

end Solutions.MNK.TicTacToeDraw
