/-
# Gobblet Gobblers: Machine-Checked First-Player Winning Strategy (13 Plies)

This module contains a **100% kernel-verified** proof that Player 1 has a forced win
in at most **13 plies** (7 Player 1 moves, 6 Player 2 moves) starting from the empty board
by opening with **Large → Center (`Square.s4`)**.

## How the Proof Works (Zero `sorry`, Zero `native_decide`, Zero Extra Axioms)
- Exploiting the `D4` symmetry invariance theorem (`GameTheory.WinsIn.act`), the entire
  winning strategy DAG collapses to just **55 non-trivial canonical Player 1 positions**
  across 6 layers (depths 3, 5, 7, 9, 11, 13), plus direct mate-in-1 moves.
- Every single node is verified bottom-up by Lean's kernel via
  `GameTheory.winsIn_of_checkNode`, exhaustively checking **every** legal opponent reply
  and reducing non-mate replies via an explicit `g : D4` symmetry to an already-proven
  lower-layer canonical position.
- Run `#print axioms Games.GobbletGobblers.first_player_wins` to confirm only standard
  Lean core axioms are used (no `Lean.ofReduceBool`).
-/

import Games.GobbletGobblers.Symmetry

namespace Games.GobbletGobblers.Strategy

open GameTheory

/-- Compact specification of one non-trivial winning strategy DAG node. -/
private structure CertNode where
  state : Board
  move : Move
  witness : Move → ReplyWitness Move D4

/-- Helper: build a `WinsIn` proof for every state in a list from per-node `checkNode` proofs. -/
private theorem winsIn_layer {k : Nat}
    (lowerStates : List Board)
    (hLower : ∀ c ∈ lowerStates, WinsIn gobbletGame (k + 1) c)
    (nodes : List CertNode)
    (hAll : nodes.all (fun n => checkNode gobbletD4Symmetry n.state n.move lowerStates n.witness) = true) :
    ∀ c ∈ lowerStates ++ nodes.map CertNode.state, WinsIn gobbletGame (k + 3) c := by
  intro c hc
  rw [List.mem_append] at hc
  rcases hc with hL | hN
  · exact WinsIn.mono (hLower c hL) (by omega)
  · rw [List.mem_map] at hN
    rcases hN with ⟨n, hn, rfl⟩
    have hchk := List.all_eq_true.mp hAll n hn
    exact winsIn_of_checkNode gobbletD4Symmetry n.state n.move lowerStates hLower n.witness hchk

private def node0 : CertNode where
  state := { c2 := { l := .p1 }, c3 := { m := .p1 }, c4 := { l := .p1 }, c5 := { l := .p2 }, c6 := { l := .p2 } }
  move := .place .medium .s0
  witness
    | .place .medium .s1 => .mate1 (.place .small .s8)
    | .place .medium .s7 => .mate1 (.place .small .s1)
    | .place .medium .s8 => .mate1 (.place .small .s1)
    | .place .small .s1 => .mate1 (.place .small .s8)
    | .place .small .s7 => .mate1 (.place .small .s1)
    | .place .small .s8 => .mate1 (.place .small .s1)
    | .slide .s5 .s0 => .mate1 (.place .small .s5)
    | .slide .s5 .s1 => .mate1 (.place .small .s5)
    | .slide .s5 .s3 => .mate1 (.place .small .s1)
    | .slide .s5 .s7 => .mate1 (.place .small .s1)
    | .slide .s5 .s8 => .mate1 (.place .small .s1)
    | .slide .s6 .s0 => .mate1 (.place .small .s6)
    | .slide .s6 .s1 => .mate1 (.place .small .s6)
    | .slide .s6 .s3 => .mate1 (.place .small .s1)
    | .slide .s6 .s7 => .mate1 (.place .small .s1)
    | .slide .s6 .s8 => .mate1 (.place .small .s1)
    | _ => .mate1 (.place .small .s0)

private def node1 : CertNode where
  state := { c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 } }
  move := .place .medium .s0
  witness
    | .place .medium .s1 => .mate1 (.place .small .s8)
    | .place .medium .s5 => .mate1 (.place .small .s1)
    | .place .medium .s7 => .mate1 (.place .small .s1)
    | .place .medium .s8 => .mate1 (.place .small .s1)
    | .place .small .s1 => .mate1 (.place .small .s8)
    | .place .small .s5 => .mate1 (.place .small .s1)
    | .place .small .s7 => .mate1 (.place .small .s1)
    | .place .small .s8 => .mate1 (.place .small .s1)
    | .slide .s3 .s0 => .mate1 (.place .small .s5)
    | .slide .s3 .s1 => .mate1 (.place .small .s5)
    | .slide .s3 .s5 => .mate1 (.place .small .s1)
    | .slide .s3 .s7 => .mate1 (.place .small .s1)
    | .slide .s3 .s8 => .mate1 (.place .small .s1)
    | .slide .s6 .s0 => .mate1 (.place .small .s6)
    | .slide .s6 .s1 => .mate1 (.place .small .s6)
    | .slide .s6 .s5 => .mate1 (.place .small .s1)
    | .slide .s6 .s7 => .mate1 (.place .small .s1)
    | .slide .s6 .s8 => .mate1 (.place .small .s1)
    | _ => .mate1 (.place .small .s0)

private def node2 : CertNode where
  state := { c2 := { m := .p2, l := .p1 }, c3 := { m := .p1 }, c4 := { l := .p1 }, c5 := { l := .p2 }, c6 := { l := .p2 } }
  move := .place .medium .s0
  witness
    | .place .medium .s1 => .mate1 (.place .small .s8)
    | .place .medium .s7 => .mate1 (.place .small .s1)
    | .place .medium .s8 => .mate1 (.place .small .s1)
    | .place .small .s1 => .mate1 (.place .small .s8)
    | .place .small .s7 => .mate1 (.place .small .s1)
    | .place .small .s8 => .mate1 (.place .small .s1)
    | .slide .s5 .s0 => .mate1 (.place .small .s5)
    | .slide .s5 .s1 => .mate1 (.place .small .s5)
    | .slide .s5 .s3 => .mate1 (.place .small .s1)
    | .slide .s5 .s7 => .mate1 (.place .small .s1)
    | .slide .s5 .s8 => .mate1 (.place .small .s1)
    | .slide .s6 .s0 => .mate1 (.place .small .s6)
    | .slide .s6 .s1 => .mate1 (.place .small .s6)
    | .slide .s6 .s3 => .mate1 (.place .small .s1)
    | .slide .s6 .s7 => .mate1 (.place .small .s1)
    | .slide .s6 .s8 => .mate1 (.place .small .s1)
    | _ => .mate1 (.place .small .s0)

private def node3 : CertNode where
  state := { c2 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 } }
  move := .place .medium .s0
  witness
    | .place .medium .s1 => .mate1 (.place .small .s8)
    | .place .medium .s5 => .mate1 (.place .small .s1)
    | .place .medium .s7 => .mate1 (.place .small .s1)
    | .place .medium .s8 => .mate1 (.place .small .s1)
    | .place .small .s1 => .mate1 (.place .small .s8)
    | .place .small .s5 => .mate1 (.place .small .s1)
    | .place .small .s7 => .mate1 (.place .small .s1)
    | .place .small .s8 => .mate1 (.place .small .s1)
    | .slide .s3 .s0 => .mate1 (.place .small .s5)
    | .slide .s3 .s1 => .mate1 (.place .small .s5)
    | .slide .s3 .s5 => .mate1 (.place .small .s1)
    | .slide .s3 .s7 => .mate1 (.place .small .s1)
    | .slide .s3 .s8 => .mate1 (.place .small .s1)
    | .slide .s6 .s0 => .mate1 (.place .small .s6)
    | .slide .s6 .s1 => .mate1 (.place .small .s6)
    | .slide .s6 .s5 => .mate1 (.place .small .s1)
    | .slide .s6 .s7 => .mate1 (.place .small .s1)
    | .slide .s6 .s8 => .mate1 (.place .small .s1)
    | _ => .mate1 (.place .small .s0)

private def node4 : CertNode where
  state := { c0 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } }
  move := .place .medium .s8
  witness
    | .place .small .s1 => .mate1 (.place .small .s5)
    | .place .small .s3 => .mate1 (.place .small .s5)
    | .place .small .s5 => .mate1 (.place .small .s7)
    | .place .small .s7 => .mate1 (.place .small .s5)
    | .slide .s0 .s1 => .mate1 (.place .small .s3)
    | .slide .s0 .s3 => .mate1 (.place .small .s1)
    | .slide .s0 .s5 => .mate1 (.place .small .s1)
    | .slide .s0 .s7 => .mate1 (.place .small .s1)
    | .slide .s0 .s8 => .mate1 (.place .small .s1)
    | .slide .s4 .s1 => .mate1 (.place .small .s4)
    | .slide .s4 .s3 => .mate1 (.place .small .s4)
    | .slide .s4 .s5 => .mate1 (.place .small .s4)
    | .slide .s4 .s7 => .mate1 (.place .small .s4)
    | .slide .s4 .s8 => .mate1 (.place .small .s4)
    | _ => .mate1 (.place .small .s0)

private def node5 : CertNode where
  state := { c0 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } }
  move := .place .medium .s5
  witness
    | .place .medium .s1 => .mate1 (.place .small .s3)
    | .place .medium .s3 => .mate1 (.slide .s0 .s3)
    | .place .medium .s6 => .mate1 (.place .small .s3)
    | .place .medium .s7 => .mate1 (.place .small .s3)
    | .place .small .s1 => .mate1 (.place .small .s3)
    | .place .small .s3 => .mate1 (.slide .s0 .s3)
    | .place .small .s6 => .mate1 (.place .small .s3)
    | .place .small .s7 => .mate1 (.place .small .s3)
    | .slide .s2 .s1 => .mate1 (.place .small .s3)
    | .slide .s2 .s3 => .mate1 (.place .small .s1)
    | .slide .s2 .s5 => .mate1 (.place .small .s1)
    | .slide .s2 .s6 => .mate1 (.place .small .s1)
    | .slide .s2 .s7 => .mate1 (.place .small .s1)
    | .slide .s8 .s1 => .mate1 (.place .small .s3)
    | .slide .s8 .s3 => .mate1 (.place .small .s8)
    | .slide .s8 .s5 => .mate1 (.place .small .s8)
    | .slide .s8 .s6 => .mate1 (.place .small .s3)
    | .slide .s8 .s7 => .mate1 (.place .small .s3)
    | _ => .mate1 (.place .small .s0)

private def node6 : CertNode where
  state := { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } }
  move := .place .medium .s5
  witness
    | .place .medium .s1 => .mate1 (.place .small .s3)
    | .place .medium .s3 => .mate1 (.slide .s0 .s3)
    | .place .medium .s6 => .mate1 (.place .small .s3)
    | .place .medium .s7 => .mate1 (.place .small .s3)
    | .place .small .s1 => .mate1 (.place .small .s3)
    | .place .small .s3 => .mate1 (.slide .s0 .s3)
    | .place .small .s6 => .mate1 (.place .small .s3)
    | .place .small .s7 => .mate1 (.place .small .s3)
    | .slide .s2 .s1 => .mate1 (.place .small .s3)
    | .slide .s2 .s3 => .mate1 (.place .small .s1)
    | .slide .s2 .s5 => .mate1 (.place .small .s1)
    | .slide .s2 .s6 => .mate1 (.place .small .s1)
    | .slide .s2 .s7 => .mate1 (.place .small .s1)
    | .slide .s8 .s1 => .mate1 (.place .small .s3)
    | .slide .s8 .s3 => .mate1 (.place .small .s8)
    | .slide .s8 .s5 => .mate1 (.place .small .s8)
    | .slide .s8 .s6 => .mate1 (.place .small .s3)
    | .slide .s8 .s7 => .mate1 (.place .small .s3)
    | _ => .mate1 (.place .small .s0)

private def node7 : CertNode where
  state := { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } }
  move := .place .medium .s7
  witness
    | .place .small .s0 => .mate1 (.place .small .s8)
    | .place .small .s3 => .mate1 (.place .small .s8)
    | .place .small .s5 => .mate1 (.place .small .s8)
    | .place .small .s8 => .mate1 (.slide .s2 .s8)
    | .slide .s1 .s0 => .mate1 (.place .small .s8)
    | .slide .s1 .s3 => .mate1 (.place .small .s0)
    | .slide .s1 .s5 => .mate1 (.place .small .s0)
    | .slide .s1 .s7 => .mate1 (.place .small .s0)
    | .slide .s1 .s8 => .mate1 (.place .small .s0)
    | .slide .s4 .s0 => .mate1 (.place .small .s4)
    | .slide .s4 .s3 => .mate1 (.place .small .s4)
    | .slide .s4 .s5 => .mate1 (.place .small .s4)
    | .slide .s4 .s7 => .mate1 (.place .small .s4)
    | .slide .s4 .s8 => .mate1 (.place .small .s4)
    | _ => .mate1 (.place .small .s0)

private def node8 : CertNode where
  state := { c0 := { l := .p2 }, c1 := { m := .p1 }, c2 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } }
  move := .place .medium .s8
  witness
    | .place .small .s3 => .mate1 (.place .small .s5)
    | .place .small .s5 => .mate1 (.place .small .s7)
    | .place .small .s7 => .mate1 (.place .small .s5)
    | .slide .s0 .s1 => .mate1 (.place .small .s5)
    | .slide .s0 .s3 => .mate1 (.place .small .s0)
    | .slide .s0 .s5 => .mate1 (.place .small .s0)
    | .slide .s0 .s7 => .mate1 (.place .small .s0)
    | .slide .s0 .s8 => .mate1 (.place .small .s0)
    | .slide .s4 .s1 => .mate1 (.place .small .s4)
    | .slide .s4 .s3 => .mate1 (.place .small .s4)
    | .slide .s4 .s5 => .mate1 (.place .small .s4)
    | .slide .s4 .s7 => .mate1 (.place .small .s4)
    | .slide .s4 .s8 => .mate1 (.place .small .s4)
    | _ => .mate1 (.place .small .s0)

private def node9 : CertNode where
  state := { c0 := { m := .p1, l := .p2 }, c1 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c7 := { l := .p2 } }
  move := .place .medium .s2
  witness
    | .place .medium .s3 => .mate1 (.place .small .s6)
    | .place .medium .s5 => .mate1 (.place .small .s6)
    | .place .medium .s6 => .mate1 (.slide .s1 .s6)
    | .place .medium .s8 => .mate1 (.place .small .s6)
    | .place .small .s3 => .mate1 (.place .small .s6)
    | .place .small .s5 => .mate1 (.place .small .s6)
    | .place .small .s6 => .mate1 (.slide .s1 .s6)
    | .place .small .s8 => .mate1 (.place .small .s6)
    | .slide .s0 .s2 => .mate1 (.place .small .s8)
    | .slide .s7 .s2 => .mate1 (.place .small .s7)
    | .slide .s7 .s3 => .mate1 (.place .small .s6)
    | .slide .s7 .s5 => .mate1 (.place .small .s6)
    | .slide .s7 .s6 => .mate1 (.place .small .s7)
    | .slide .s7 .s8 => .mate1 (.place .small .s6)
    | _ => .mate1 (.place .small .s0)

private def node10 : CertNode where
  state := { c0 := { m := .p1, l := .p2 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 } }
  move := .place .medium .s8
  witness
    | .place .small .s1 => .mate1 (.place .small .s2)
    | .place .small .s2 => .mate1 (.slide .s3 .s2)
    | .place .small .s6 => .mate1 (.place .small .s2)
    | .place .small .s7 => .mate1 (.place .small .s2)
    | .slide .s0 .s1 => .mate1 (.place .small .s2)
    | .slide .s0 .s2 => .mate1 (.place .small .s6)
    | .slide .s0 .s6 => .mate1 (.place .small .s2)
    | .slide .s0 .s7 => .mate1 (.place .small .s2)
    | .slide .s0 .s8 => .mate1 (.place .small .s6)
    | .slide .s4 .s1 => .mate1 (.place .small .s2)
    | .slide .s4 .s2 => .mate1 (.place .small .s4)
    | .slide .s4 .s6 => .mate1 (.place .small .s2)
    | .slide .s4 .s7 => .mate1 (.place .small .s2)
    | .slide .s4 .s8 => .mate1 (.place .small .s4)
    | _ => .mate1 (.place .small .s0)

private def node11 : CertNode where
  state := { c0 := { m := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { l := .p2 } }
  move := .place .medium .s2
  witness
    | .place .small .s1 => .mate1 (.place .small .s8)
    | .place .small .s7 => .mate1 (.place .small .s1)
    | .place .small .s8 => .mate1 (.place .small .s1)
    | .slide .s4 .s0 => .mate1 (.place .small .s4)
    | .slide .s4 .s1 => .mate1 (.place .small .s4)
    | .slide .s4 .s2 => .mate1 (.place .small .s4)
    | .slide .s4 .s7 => .mate1 (.place .small .s1)
    | .slide .s4 .s8 => .mate1 (.place .small .s1)
    | .slide .s6 .s0 => .mate1 (.place .small .s8)
    | .slide .s6 .s1 => .mate1 (.place .small .s6)
    | .slide .s6 .s2 => .mate1 (.place .small .s6)
    | .slide .s6 .s7 => .mate1 (.place .small .s1)
    | .slide .s6 .s8 => .mate1 (.place .small .s1)
    | _ => .mate1 (.place .small .s0)

private def node12 : CertNode where
  state := { c0 := { s := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } }
  move := .place .medium .s5
  witness
    | .place .medium .s1 => .mate1 (.place .small .s3)
    | .place .medium .s3 => .mate1 (.slide .s0 .s3)
    | .place .medium .s6 => .mate1 (.place .small .s3)
    | .place .medium .s7 => .mate1 (.place .small .s3)
    | .place .small .s1 => .mate1 (.place .small .s3)
    | .place .small .s3 => .mate1 (.slide .s0 .s3)
    | .place .small .s6 => .mate1 (.place .small .s3)
    | .place .small .s7 => .mate1 (.place .small .s3)
    | .slide .s2 .s1 => .mate1 (.place .small .s3)
    | .slide .s2 .s3 => .mate1 (.place .small .s1)
    | .slide .s2 .s5 => .mate1 (.place .small .s1)
    | .slide .s2 .s6 => .mate1 (.place .small .s1)
    | .slide .s2 .s7 => .mate1 (.place .small .s1)
    | .slide .s8 .s1 => .mate1 (.place .small .s3)
    | .slide .s8 .s3 => .mate1 (.place .small .s8)
    | .slide .s8 .s5 => .mate1 (.place .small .s8)
    | .slide .s8 .s6 => .mate1 (.place .small .s3)
    | .slide .s8 .s7 => .mate1 (.place .small .s3)
    | _ => .mate1 (.place .small .s0)

private def node13 : CertNode where
  state := { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c8 := { s := .p2, l := .p2 } }
  move := .place .small .s2
  witness
    | .place .small .s5 => .mate1 (.place .medium .s6)
    | .place .small .s6 => .mate1 (.place .medium .s6)
    | .place .small .s7 => .mate1 (.place .medium .s6)
    | .slide .s1 .s2 => .mate1 (.place .medium .s7)
    | .slide .s3 .s2 => .mate1 (.place .medium .s5)
    | .slide .s3 .s5 => .mate1 (.place .medium .s6)
    | .slide .s3 .s6 => .mate1 (.place .medium .s5)
    | .slide .s3 .s7 => .mate1 (.place .medium .s5)
    | .slide .s8 .s2 => .mate1 (.place .medium .s8)
    | .slide .s8 .s3 => .mate1 (.place .medium .s6)
    | .slide .s8 .s5 => .mate1 (.place .medium .s6)
    | .slide .s8 .s6 => .mate1 (.place .medium .s8)
    | .slide .s8 .s7 => .mate1 (.place .medium .s6)
    | _ => .mate1 (.place .small .s0)

private def node14 : CertNode where
  state := { c0 := { m := .p1, l := .p2 }, c2 := { s := .p2, m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } }
  move := .place .medium .s8
  witness
    | .place .small .s1 => .mate1 (.place .small .s5)
    | .place .small .s3 => .mate1 (.place .small .s5)
    | .place .small .s5 => .mate1 (.place .small .s7)
    | .place .small .s7 => .mate1 (.place .small .s5)
    | .slide .s0 .s1 => .mate1 (.place .small .s3)
    | .slide .s0 .s3 => .mate1 (.place .small .s1)
    | .slide .s0 .s5 => .mate1 (.place .small .s1)
    | .slide .s0 .s7 => .mate1 (.place .small .s1)
    | .slide .s0 .s8 => .mate1 (.place .small .s1)
    | .slide .s4 .s1 => .mate1 (.place .small .s4)
    | .slide .s4 .s3 => .mate1 (.place .small .s4)
    | .slide .s4 .s5 => .mate1 (.place .small .s4)
    | .slide .s4 .s7 => .mate1 (.place .small .s4)
    | .slide .s4 .s8 => .mate1 (.place .small .s4)
    | _ => .mate1 (.place .small .s0)

private def node15 : CertNode where
  state := { c0 := { m := .p1, l := .p2 }, c1 := { s := .p2, l := .p1 }, c4 := { l := .p1 }, c7 := { l := .p2 } }
  move := .place .medium .s2
  witness
    | .place .medium .s3 => .mate1 (.place .small .s6)
    | .place .medium .s5 => .mate1 (.place .small .s6)
    | .place .medium .s6 => .mate1 (.slide .s1 .s6)
    | .place .medium .s8 => .mate1 (.place .small .s6)
    | .place .small .s3 => .mate1 (.place .small .s6)
    | .place .small .s5 => .mate1 (.place .small .s6)
    | .place .small .s6 => .mate1 (.slide .s1 .s6)
    | .place .small .s8 => .mate1 (.place .small .s6)
    | .slide .s0 .s2 => .mate1 (.place .small .s8)
    | .slide .s7 .s2 => .mate1 (.place .small .s7)
    | .slide .s7 .s3 => .mate1 (.place .small .s6)
    | .slide .s7 .s5 => .mate1 (.place .small .s6)
    | .slide .s7 .s6 => .mate1 (.place .small .s7)
    | .slide .s7 .s8 => .mate1 (.place .small .s6)
    | _ => .mate1 (.place .small .s0)

private def node16 : CertNode where
  state := { c0 := { m := .p1, l := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c7 := { s := .p2, l := .p2 } }
  move := .place .small .s6
  witness
    | .place .small .s3 => .mate1 (.slide .s1 .s2)
    | .place .small .s5 => .mate1 (.slide .s1 .s2)
    | .place .small .s8 => .mate1 (.slide .s1 .s2)
    | .slide .s0 .s2 => .mate1 (.place .medium .s3)
    | .slide .s0 .s3 => .mate1 (.place .medium .s8)
    | .slide .s0 .s5 => .mate1 (.place .medium .s3)
    | .slide .s0 .s6 => .mate1 (.place .medium .s8)
    | .slide .s0 .s8 => .mate1 (.place .medium .s3)
    | .slide .s2 .s6 => .mate1 (.slide .s1 .s6)
    | .slide .s7 .s2 => .mate1 (.place .medium .s7)
    | .slide .s7 .s3 => .mate1 (.place .medium .s7)
    | .slide .s7 .s5 => .mate1 (.place .medium .s7)
    | .slide .s7 .s6 => .mate1 (.place .medium .s7)
    | .slide .s7 .s8 => .mate1 (.place .medium .s7)
    | _ => .mate1 (.place .small .s0)

private def node17 : CertNode where
  state := { c0 := { m := .p1, l := .p2 }, c3 := { s := .p2, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 } }
  move := .place .medium .s8
  witness
    | .place .small .s1 => .mate1 (.place .small .s2)
    | .place .small .s2 => .mate1 (.slide .s3 .s2)
    | .place .small .s6 => .mate1 (.place .small .s2)
    | .place .small .s7 => .mate1 (.place .small .s2)
    | .slide .s0 .s1 => .mate1 (.place .small .s2)
    | .slide .s0 .s2 => .mate1 (.place .small .s6)
    | .slide .s0 .s6 => .mate1 (.place .small .s2)
    | .slide .s0 .s7 => .mate1 (.place .small .s2)
    | .slide .s0 .s8 => .mate1 (.place .small .s6)
    | .slide .s4 .s1 => .mate1 (.place .small .s2)
    | .slide .s4 .s2 => .mate1 (.place .small .s4)
    | .slide .s4 .s6 => .mate1 (.place .small .s2)
    | .slide .s4 .s7 => .mate1 (.place .small .s2)
    | .slide .s4 .s8 => .mate1 (.place .small .s4)
    | _ => .mate1 (.place .small .s0)

private def node18 : CertNode where
  state := { c0 := { m := .p1 }, c3 := { s := .p2, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { l := .p2 } }
  move := .place .medium .s2
  witness
    | .place .small .s1 => .mate1 (.place .small .s8)
    | .place .small .s7 => .mate1 (.place .small .s1)
    | .place .small .s8 => .mate1 (.place .small .s1)
    | .slide .s4 .s0 => .mate1 (.place .small .s4)
    | .slide .s4 .s1 => .mate1 (.place .small .s4)
    | .slide .s4 .s2 => .mate1 (.place .small .s4)
    | .slide .s4 .s7 => .mate1 (.place .small .s1)
    | .slide .s4 .s8 => .mate1 (.place .small .s1)
    | .slide .s6 .s0 => .mate1 (.place .small .s8)
    | .slide .s6 .s1 => .mate1 (.place .small .s6)
    | .slide .s6 .s2 => .mate1 (.place .small .s6)
    | .slide .s6 .s7 => .mate1 (.place .small .s1)
    | .slide .s6 .s8 => .mate1 (.place .small .s1)
    | _ => .mate1 (.place .small .s0)

private def node19 : CertNode where
  state := { c0 := { l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } }
  move := .place .medium .s5
  witness
    | .place .medium .s1 => .mate1 (.place .medium .s3)
    | .place .medium .s3 => .mate1 (.slide .s0 .s3)
    | .place .medium .s6 => .mate1 (.place .medium .s3)
    | .place .medium .s7 => .mate1 (.place .medium .s3)
    | .place .small .s1 => .mate1 (.place .medium .s3)
    | .place .small .s3 => .mate1 (.place .medium .s3)
    | .place .small .s6 => .mate1 (.place .medium .s3)
    | .place .small .s7 => .mate1 (.place .medium .s3)
    | .slide .s2 .s1 => .mate1 (.place .medium .s3)
    | .slide .s2 .s3 => .toChild .fh 0
    | .slide .s2 .s5 => .toChild .fh 1
    | .slide .s2 .s6 => .mate1 (.place .medium .s3)
    | .slide .s2 .s7 => .mate1 (.place .medium .s3)
    | .slide .s8 .s1 => .mate1 (.place .medium .s3)
    | .slide .s8 .s3 => .mate1 (.place .medium .s8)
    | .slide .s8 .s5 => .mate1 (.place .medium .s8)
    | .slide .s8 .s6 => .mate1 (.place .medium .s3)
    | .slide .s8 .s7 => .mate1 (.place .medium .s3)
    | _ => .mate1 (.place .small .s0)

private def node20 : CertNode where
  state := { c0 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } }
  move := .place .medium .s5
  witness
    | .place .medium .s1 => .mate1 (.place .medium .s3)
    | .place .medium .s3 => .mate1 (.slide .s0 .s3)
    | .place .medium .s6 => .mate1 (.place .medium .s3)
    | .place .medium .s7 => .mate1 (.place .medium .s3)
    | .place .small .s1 => .mate1 (.place .medium .s3)
    | .place .small .s3 => .mate1 (.place .medium .s3)
    | .place .small .s6 => .mate1 (.place .medium .s3)
    | .place .small .s7 => .mate1 (.place .medium .s3)
    | .slide .s2 .s1 => .mate1 (.place .medium .s3)
    | .slide .s2 .s3 => .toChild .fh 2
    | .slide .s2 .s5 => .toChild .fh 3
    | .slide .s2 .s6 => .mate1 (.place .medium .s3)
    | .slide .s2 .s7 => .mate1 (.place .medium .s3)
    | .slide .s8 .s1 => .mate1 (.place .medium .s3)
    | .slide .s8 .s3 => .mate1 (.place .medium .s8)
    | .slide .s8 .s5 => .mate1 (.place .medium .s8)
    | .slide .s8 .s6 => .mate1 (.place .medium .s3)
    | .slide .s8 .s7 => .mate1 (.place .medium .s3)
    | _ => .mate1 (.place .small .s0)

private def node21 : CertNode where
  state := { c0 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } }
  move := .place .medium .s8
  witness
    | .place .small .s1 => .mate1 (.place .medium .s5)
    | .place .small .s3 => .mate1 (.place .medium .s5)
    | .place .small .s5 => .mate1 (.place .medium .s5)
    | .place .small .s7 => .mate1 (.place .medium .s5)
    | .slide .s0 .s1 => .mate1 (.place .medium .s5)
    | .slide .s0 .s3 => .mate1 (.place .medium .s5)
    | .slide .s0 .s5 => .mate1 (.place .medium .s7)
    | .slide .s0 .s7 => .mate1 (.place .medium .s5)
    | .slide .s0 .s8 => .toChild .r180 4
    | .slide .s4 .s1 => .mate1 (.place .medium .s4)
    | .slide .s4 .s3 => .mate1 (.place .medium .s4)
    | .slide .s4 .s5 => .mate1 (.place .medium .s4)
    | .slide .s4 .s7 => .mate1 (.place .medium .s4)
    | .slide .s4 .s8 => .mate1 (.place .medium .s4)
    | _ => .mate1 (.place .small .s0)

private def node22 : CertNode where
  state := { c2 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } }
  move := .place .medium .s0
  witness
    | .place .large .s0 => .toChild .e 4
    | .place .large .s1 => .mate1 (.place .medium .s3)
    | .place .large .s3 => .mate1 (.place .medium .s1)
    | .place .large .s5 => .mate1 (.place .medium .s1)
    | .place .large .s7 => .mate1 (.place .medium .s1)
    | .place .large .s8 => .mate1 (.place .medium .s1)
    | .place .small .s1 => .mate1 (.place .medium .s1)
    | .place .small .s3 => .mate1 (.place .medium .s1)
    | .place .small .s5 => .mate1 (.place .medium .s1)
    | .place .small .s7 => .mate1 (.place .medium .s1)
    | .place .small .s8 => .mate1 (.place .medium .s1)
    | .slide .s4 .s0 => .mate1 (.place .medium .s4)
    | .slide .s4 .s1 => .mate1 (.place .medium .s3)
    | .slide .s4 .s3 => .mate1 (.place .medium .s1)
    | .slide .s4 .s5 => .mate1 (.place .medium .s1)
    | .slide .s4 .s7 => .mate1 (.place .medium .s1)
    | .slide .s4 .s8 => .mate1 (.place .medium .s1)
    | _ => .mate1 (.place .small .s0)

private def node23 : CertNode where
  state := { c0 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c8 := { l := .p2 } }
  move := .place .medium .s2
  witness
    | .place .large .s1 => .mate1 (.place .medium .s6)
    | .place .large .s2 => .toChild .e 5
    | .place .large .s3 => .mate1 (.place .medium .s1)
    | .place .large .s5 => .mate1 (.place .medium .s1)
    | .place .large .s6 => .mate1 (.place .medium .s1)
    | .place .large .s7 => .mate1 (.place .medium .s1)
    | .place .medium .s1 => .mate1 (.place .medium .s6)
    | .place .medium .s3 => .mate1 (.place .medium .s1)
    | .place .medium .s5 => .mate1 (.place .medium .s1)
    | .place .medium .s6 => .mate1 (.place .medium .s1)
    | .place .medium .s7 => .mate1 (.place .medium .s1)
    | .place .small .s1 => .mate1 (.place .medium .s1)
    | .place .small .s3 => .mate1 (.place .medium .s1)
    | .place .small .s5 => .mate1 (.place .medium .s1)
    | .place .small .s6 => .mate1 (.place .medium .s1)
    | .place .small .s7 => .mate1 (.place .medium .s1)
    | .slide .s8 .s1 => .mate1 (.place .medium .s6)
    | .slide .s8 .s2 => .mate1 (.place .medium .s8)
    | .slide .s8 .s3 => .mate1 (.place .medium .s1)
    | .slide .s8 .s5 => .mate1 (.place .medium .s1)
    | .slide .s8 .s6 => .mate1 (.place .medium .s1)
    | .slide .s8 .s7 => .mate1 (.place .medium .s1)
    | _ => .mate1 (.place .small .s0)

private def node24 : CertNode where
  state := { c0 := { l := .p1 }, c4 := { l := .p1 }, c8 := { l := .p2 } }
  move := .place .medium .s2
  witness
    | .place .large .s1 => .mate1 (.place .medium .s6)
    | .place .large .s2 => .toChild .e 6
    | .place .large .s3 => .mate1 (.place .medium .s1)
    | .place .large .s5 => .mate1 (.place .medium .s1)
    | .place .large .s6 => .mate1 (.place .medium .s1)
    | .place .large .s7 => .mate1 (.place .medium .s1)
    | .place .medium .s1 => .mate1 (.place .medium .s6)
    | .place .medium .s3 => .mate1 (.place .medium .s1)
    | .place .medium .s5 => .mate1 (.place .medium .s1)
    | .place .medium .s6 => .mate1 (.place .medium .s1)
    | .place .medium .s7 => .mate1 (.place .medium .s1)
    | .place .small .s1 => .mate1 (.place .medium .s1)
    | .place .small .s3 => .mate1 (.place .medium .s1)
    | .place .small .s5 => .mate1 (.place .medium .s1)
    | .place .small .s6 => .mate1 (.place .medium .s1)
    | .place .small .s7 => .mate1 (.place .medium .s1)
    | .slide .s8 .s1 => .mate1 (.place .medium .s6)
    | .slide .s8 .s2 => .mate1 (.place .medium .s8)
    | .slide .s8 .s3 => .mate1 (.place .medium .s1)
    | .slide .s8 .s5 => .mate1 (.place .medium .s1)
    | .slide .s8 .s6 => .mate1 (.place .medium .s1)
    | .slide .s8 .s7 => .mate1 (.place .medium .s1)
    | _ => .mate1 (.place .small .s0)

private def node25 : CertNode where
  state := { c0 := { l := .p1 }, c1 := { l := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } }
  move := .place .medium .s2
  witness
    | .place .medium .s3 => .mate1 (.place .medium .s6)
    | .place .medium .s5 => .mate1 (.place .medium .s6)
    | .place .medium .s6 => .mate1 (.slide .s0 .s6)
    | .place .medium .s7 => .mate1 (.place .medium .s6)
    | .place .small .s3 => .mate1 (.place .medium .s6)
    | .place .small .s5 => .mate1 (.place .medium .s6)
    | .place .small .s6 => .mate1 (.place .medium .s6)
    | .place .small .s7 => .mate1 (.place .medium .s6)
    | .slide .s1 .s2 => .toChild .e 6
    | .slide .s1 .s3 => .mate1 (.place .medium .s1)
    | .slide .s1 .s5 => .mate1 (.place .medium .s1)
    | .slide .s1 .s6 => .mate1 (.place .medium .s1)
    | .slide .s1 .s7 => .mate1 (.place .medium .s1)
    | .slide .s8 .s2 => .mate1 (.place .medium .s8)
    | .slide .s8 .s3 => .mate1 (.place .medium .s6)
    | .slide .s8 .s5 => .mate1 (.place .medium .s6)
    | .slide .s8 .s6 => .mate1 (.place .medium .s8)
    | .slide .s8 .s7 => .mate1 (.place .medium .s6)
    | _ => .mate1 (.place .small .s0)

private def node26 : CertNode where
  state := { c0 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { l := .p2 }, c8 := { l := .p2 } }
  move := .place .medium .s2
  witness
    | .place .medium .s1 => .mate1 (.place .medium .s6)
    | .place .medium .s3 => .mate1 (.place .medium .s1)
    | .place .medium .s6 => .mate1 (.place .medium .s1)
    | .place .medium .s7 => .mate1 (.place .medium .s1)
    | .place .small .s1 => .mate1 (.place .medium .s1)
    | .place .small .s3 => .mate1 (.place .medium .s1)
    | .place .small .s6 => .mate1 (.place .medium .s1)
    | .place .small .s7 => .mate1 (.place .medium .s1)
    | .slide .s5 .s1 => .mate1 (.place .medium .s6)
    | .slide .s5 .s2 => .toChild .e 5
    | .slide .s5 .s3 => .mate1 (.place .medium .s1)
    | .slide .s5 .s6 => .mate1 (.place .medium .s1)
    | .slide .s5 .s7 => .mate1 (.place .medium .s1)
    | .slide .s8 .s1 => .mate1 (.place .medium .s6)
    | .slide .s8 .s2 => .mate1 (.place .medium .s8)
    | .slide .s8 .s3 => .mate1 (.place .medium .s1)
    | .slide .s8 .s6 => .mate1 (.place .medium .s1)
    | .slide .s8 .s7 => .mate1 (.place .medium .s1)
    | _ => .mate1 (.place .small .s0)

private def node27 : CertNode where
  state := { c1 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } }
  move := .place .medium .s7
  witness
    | .place .small .s0 => .mate1 (.place .medium .s8)
    | .place .small .s3 => .mate1 (.place .medium .s8)
    | .place .small .s5 => .mate1 (.place .medium .s8)
    | .place .small .s8 => .mate1 (.place .medium .s8)
    | .slide .s1 .s0 => .mate1 (.place .medium .s8)
    | .slide .s1 .s3 => .mate1 (.place .medium .s8)
    | .slide .s1 .s5 => .mate1 (.place .medium .s8)
    | .slide .s1 .s7 => .toChild .r180 7
    | .slide .s1 .s8 => .toChild .r180 8
    | .slide .s4 .s0 => .mate1 (.place .medium .s4)
    | .slide .s4 .s3 => .mate1 (.place .medium .s4)
    | .slide .s4 .s5 => .mate1 (.place .medium .s4)
    | .slide .s4 .s7 => .mate1 (.place .medium .s4)
    | .slide .s4 .s8 => .mate1 (.place .medium .s4)
    | _ => .mate1 (.place .small .s0)

private def node28 : CertNode where
  state := { c1 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c7 := { l := .p2 } }
  move := .place .medium .s0
  witness
    | .place .large .s0 => .toChild .e 9
    | .place .large .s2 => .mate1 (.place .medium .s8)
    | .place .large .s3 => .mate1 (.place .medium .s2)
    | .place .large .s5 => .mate1 (.place .medium .s2)
    | .place .large .s6 => .mate1 (.place .medium .s2)
    | .place .large .s8 => .mate1 (.place .medium .s2)
    | .place .medium .s2 => .mate1 (.place .medium .s8)
    | .place .medium .s3 => .mate1 (.place .medium .s2)
    | .place .medium .s5 => .mate1 (.place .medium .s2)
    | .place .medium .s6 => .mate1 (.place .medium .s2)
    | .place .medium .s8 => .mate1 (.place .medium .s2)
    | .place .small .s2 => .mate1 (.place .medium .s2)
    | .place .small .s3 => .mate1 (.place .medium .s2)
    | .place .small .s5 => .mate1 (.place .medium .s2)
    | .place .small .s6 => .mate1 (.place .medium .s2)
    | .place .small .s8 => .mate1 (.place .medium .s2)
    | .slide .s7 .s0 => .mate1 (.place .medium .s7)
    | .slide .s7 .s2 => .mate1 (.place .medium .s7)
    | .slide .s7 .s3 => .mate1 (.place .medium .s2)
    | .slide .s7 .s5 => .mate1 (.place .medium .s2)
    | .slide .s7 .s6 => .mate1 (.place .medium .s2)
    | .slide .s7 .s8 => .mate1 (.place .medium .s2)
    | _ => .mate1 (.place .small .s0)

private def node29 : CertNode where
  state := { c3 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 } }
  move := .place .medium .s0
  witness
    | .place .large .s0 => .toChild .e 10
    | .place .large .s1 => .mate1 (.place .medium .s6)
    | .place .large .s2 => .mate1 (.place .medium .s6)
    | .place .large .s6 => .toChild .e 11
    | .place .large .s7 => .mate1 (.place .medium .s6)
    | .place .large .s8 => .mate1 (.place .medium .s6)
    | .place .small .s1 => .mate1 (.place .medium .s6)
    | .place .small .s2 => .mate1 (.place .medium .s6)
    | .place .small .s6 => .mate1 (.place .medium .s6)
    | .place .small .s7 => .mate1 (.place .medium .s6)
    | .place .small .s8 => .mate1 (.place .medium .s6)
    | .slide .s4 .s0 => .mate1 (.place .medium .s4)
    | .slide .s4 .s1 => .mate1 (.place .medium .s4)
    | .slide .s4 .s2 => .mate1 (.place .medium .s4)
    | .slide .s4 .s6 => .mate1 (.place .medium .s4)
    | .slide .s4 .s7 => .mate1 (.place .medium .s4)
    | .slide .s4 .s8 => .mate1 (.place .medium .s4)
    | _ => .mate1 (.place .small .s0)

private def node30 : CertNode where
  state := { c0 := { s := .p2, l := .p1 }, c4 := { l := .p1 }, c8 := { l := .p2 } }
  move := .place .medium .s2
  witness
    | .place .large .s1 => .mate1 (.place .medium .s6)
    | .place .large .s2 => .toChild .e 12
    | .place .large .s3 => .mate1 (.place .medium .s1)
    | .place .large .s5 => .mate1 (.place .medium .s1)
    | .place .large .s6 => .mate1 (.place .medium .s1)
    | .place .large .s7 => .mate1 (.place .medium .s1)
    | .place .medium .s1 => .mate1 (.place .medium .s6)
    | .place .medium .s3 => .mate1 (.place .medium .s1)
    | .place .medium .s5 => .mate1 (.place .medium .s1)
    | .place .medium .s6 => .mate1 (.place .medium .s1)
    | .place .medium .s7 => .mate1 (.place .medium .s1)
    | .place .small .s1 => .mate1 (.place .medium .s1)
    | .place .small .s3 => .mate1 (.place .medium .s1)
    | .place .small .s5 => .mate1 (.place .medium .s1)
    | .place .small .s6 => .mate1 (.place .medium .s1)
    | .place .small .s7 => .mate1 (.place .medium .s1)
    | .slide .s8 .s1 => .mate1 (.place .medium .s6)
    | .slide .s8 .s2 => .mate1 (.place .medium .s8)
    | .slide .s8 .s3 => .mate1 (.place .medium .s1)
    | .slide .s8 .s5 => .mate1 (.place .medium .s1)
    | .slide .s8 .s6 => .mate1 (.place .medium .s1)
    | .slide .s8 .s7 => .mate1 (.place .medium .s1)
    | _ => .mate1 (.place .small .s0)

private def node31 : CertNode where
  state := { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { s := .p2, l := .p2 } }
  move := .place .small .s3
  witness
    | .place .medium .s2 => .mate1 (.place .medium .s5)
    | .place .medium .s3 => .toChild .e 13
    | .place .medium .s5 => .mate1 (.place .medium .s6)
    | .place .medium .s6 => .mate1 (.place .medium .s5)
    | .place .medium .s7 => .mate1 (.place .medium .s5)
    | .place .small .s2 => .mate1 (.place .medium .s5)
    | .place .small .s5 => .mate1 (.place .medium .s5)
    | .place .small .s6 => .mate1 (.place .medium .s5)
    | .place .small .s7 => .mate1 (.place .medium .s5)
    | .slide .s1 .s2 => .mate1 (.place .medium .s5)
    | .slide .s1 .s3 => .mate1 (.place .medium .s2)
    | .slide .s1 .s5 => .mate1 (.place .medium .s2)
    | .slide .s1 .s6 => .mate1 (.place .medium .s2)
    | .slide .s1 .s7 => .mate1 (.place .medium .s2)
    | .slide .s8 .s2 => .mate1 (.place .medium .s5)
    | .slide .s8 .s3 => .mate1 (.place .medium .s8)
    | .slide .s8 .s5 => .mate1 (.place .medium .s6)
    | .slide .s8 .s6 => .mate1 (.place .medium .s5)
    | .slide .s8 .s7 => .mate1 (.place .medium .s5)
    | _ => .mate1 (.place .small .s0)

private def node32 : CertNode where
  state := { c2 := { s := .p2, m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } }
  move := .place .medium .s0
  witness
    | .place .large .s0 => .toChild .e 14
    | .place .large .s1 => .mate1 (.place .medium .s3)
    | .place .large .s3 => .mate1 (.place .medium .s1)
    | .place .large .s5 => .mate1 (.place .medium .s1)
    | .place .large .s7 => .mate1 (.place .medium .s1)
    | .place .large .s8 => .mate1 (.place .medium .s1)
    | .place .small .s1 => .mate1 (.place .medium .s1)
    | .place .small .s3 => .mate1 (.place .medium .s1)
    | .place .small .s5 => .mate1 (.place .medium .s1)
    | .place .small .s7 => .mate1 (.place .medium .s1)
    | .place .small .s8 => .mate1 (.place .medium .s1)
    | .slide .s4 .s0 => .mate1 (.place .medium .s4)
    | .slide .s4 .s1 => .mate1 (.place .medium .s3)
    | .slide .s4 .s3 => .mate1 (.place .medium .s1)
    | .slide .s4 .s5 => .mate1 (.place .medium .s1)
    | .slide .s4 .s7 => .mate1 (.place .medium .s1)
    | .slide .s4 .s8 => .mate1 (.place .medium .s1)
    | _ => .mate1 (.place .small .s0)

private def node33 : CertNode where
  state := { c1 := { s := .p2, l := .p1 }, c4 := { l := .p1 }, c7 := { l := .p2 } }
  move := .place .medium .s0
  witness
    | .place .large .s0 => .toChild .e 15
    | .place .large .s2 => .mate1 (.place .medium .s8)
    | .place .large .s3 => .mate1 (.place .medium .s2)
    | .place .large .s5 => .mate1 (.place .medium .s2)
    | .place .large .s6 => .mate1 (.place .medium .s2)
    | .place .large .s8 => .mate1 (.place .medium .s2)
    | .place .medium .s2 => .mate1 (.place .medium .s8)
    | .place .medium .s3 => .mate1 (.place .medium .s2)
    | .place .medium .s5 => .mate1 (.place .medium .s2)
    | .place .medium .s6 => .mate1 (.place .medium .s2)
    | .place .medium .s8 => .mate1 (.place .medium .s2)
    | .place .small .s2 => .mate1 (.place .medium .s2)
    | .place .small .s3 => .mate1 (.place .medium .s2)
    | .place .small .s5 => .mate1 (.place .medium .s2)
    | .place .small .s6 => .mate1 (.place .medium .s2)
    | .place .small .s8 => .mate1 (.place .medium .s2)
    | .slide .s7 .s0 => .mate1 (.place .medium .s7)
    | .slide .s7 .s2 => .mate1 (.place .medium .s7)
    | .slide .s7 .s3 => .mate1 (.place .medium .s2)
    | .slide .s7 .s5 => .mate1 (.place .medium .s2)
    | .slide .s7 .s6 => .mate1 (.place .medium .s2)
    | .slide .s7 .s8 => .mate1 (.place .medium .s2)
    | _ => .mate1 (.place .small .s0)

private def node34 : CertNode where
  state := { c0 := { m := .p1, l := .p2 }, c1 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c7 := { s := .p2, l := .p2 } }
  move := .place .small .s2
  witness
    | .place .medium .s2 => .toChild .e 16
    | .place .medium .s3 => .mate1 (.place .medium .s6)
    | .place .medium .s5 => .mate1 (.place .medium .s6)
    | .place .medium .s6 => .mate1 (.slide .s1 .s6)
    | .place .medium .s8 => .mate1 (.place .medium .s6)
    | .place .small .s3 => .mate1 (.place .medium .s6)
    | .place .small .s5 => .mate1 (.place .medium .s6)
    | .place .small .s6 => .mate1 (.place .medium .s6)
    | .place .small .s8 => .mate1 (.place .medium .s6)
    | .slide .s0 .s2 => .mate1 (.place .medium .s8)
    | .slide .s7 .s2 => .mate1 (.place .medium .s7)
    | .slide .s7 .s3 => .mate1 (.place .medium .s6)
    | .slide .s7 .s5 => .mate1 (.place .medium .s6)
    | .slide .s7 .s6 => .mate1 (.place .medium .s7)
    | .slide .s7 .s8 => .mate1 (.place .medium .s6)
    | _ => .mate1 (.place .small .s0)

private def node35 : CertNode where
  state := { c3 := { s := .p2, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 } }
  move := .place .medium .s0
  witness
    | .place .large .s0 => .toChild .e 17
    | .place .large .s1 => .mate1 (.place .medium .s6)
    | .place .large .s2 => .mate1 (.place .medium .s6)
    | .place .large .s6 => .toChild .e 18
    | .place .large .s7 => .mate1 (.place .medium .s6)
    | .place .large .s8 => .mate1 (.place .medium .s6)
    | .place .small .s1 => .mate1 (.place .medium .s6)
    | .place .small .s2 => .mate1 (.place .medium .s6)
    | .place .small .s6 => .mate1 (.place .medium .s6)
    | .place .small .s7 => .mate1 (.place .medium .s6)
    | .place .small .s8 => .mate1 (.place .medium .s6)
    | .slide .s4 .s0 => .mate1 (.place .medium .s4)
    | .slide .s4 .s1 => .mate1 (.place .medium .s4)
    | .slide .s4 .s2 => .mate1 (.place .medium .s4)
    | .slide .s4 .s6 => .mate1 (.place .medium .s4)
    | .slide .s4 .s7 => .mate1 (.place .medium .s4)
    | .slide .s4 .s8 => .mate1 (.place .medium .s4)
    | _ => .mate1 (.place .small .s0)

private def node36 : CertNode where
  state := { c0 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } }
  move := .slide .s4 .s8
  witness
    | .place .large .s1 => .mate1 (.place .medium .s4)
    | .place .large .s3 => .mate1 (.place .medium .s4)
    | .place .large .s4 => .toChild .r270 21
    | .place .large .s5 => .mate1 (.place .medium .s4)
    | .place .large .s6 => .mate1 (.place .medium .s4)
    | .place .large .s7 => .mate1 (.place .medium .s4)
    | .place .small .s1 => .mate1 (.place .medium .s4)
    | .place .small .s3 => .mate1 (.place .medium .s4)
    | .place .small .s4 => .mate1 (.place .medium .s4)
    | .place .small .s5 => .mate1 (.place .medium .s4)
    | .place .small .s6 => .mate1 (.place .medium .s4)
    | .place .small .s7 => .mate1 (.place .medium .s4)
    | .slide .s2 .s1 => .mate1 (.place .medium .s4)
    | .slide .s2 .s3 => .mate1 (.place .medium .s4)
    | .slide .s2 .s4 => .toChild .r90 22
    | .slide .s2 .s5 => .mate1 (.place .medium .s4)
    | .slide .s2 .s6 => .mate1 (.place .medium .s4)
    | .slide .s2 .s7 => .mate1 (.place .medium .s4)
    | _ => .mate1 (.place .small .s0)

private def node37 : CertNode where
  state := { c0 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { l := .p2 }, c8 := { m := .p2 } }
  move := .slide .s4 .s8
  witness
    | .place .large .s1 => .mate1 (.place .medium .s4)
    | .place .large .s2 => .mate1 (.place .medium .s4)
    | .place .large .s3 => .mate1 (.place .medium .s4)
    | .place .large .s4 => .toChild .r270 27
    | .place .large .s6 => .mate1 (.place .medium .s4)
    | .place .large .s7 => .mate1 (.place .medium .s4)
    | .place .small .s1 => .mate1 (.place .medium .s4)
    | .place .small .s2 => .mate1 (.place .medium .s4)
    | .place .small .s3 => .mate1 (.place .medium .s4)
    | .place .small .s4 => .mate1 (.place .medium .s4)
    | .place .small .s6 => .mate1 (.place .medium .s4)
    | .place .small .s7 => .mate1 (.place .medium .s4)
    | .slide .s5 .s1 => .mate1 (.place .medium .s4)
    | .slide .s5 .s2 => .mate1 (.place .medium .s4)
    | .slide .s5 .s3 => .mate1 (.place .medium .s4)
    | .slide .s5 .s4 => .toChild .r90 22
    | .slide .s5 .s6 => .mate1 (.place .medium .s4)
    | .slide .s5 .s7 => .mate1 (.place .medium .s4)
    | _ => .mate1 (.place .small .s0)

private def node38 : CertNode where
  state := { c0 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c8 := { m := .p2 } }
  move := .slide .s4 .s8
  witness
    | .place .large .s1 => .mate1 (.place .medium .s4)
    | .place .large .s2 => .mate1 (.place .medium .s4)
    | .place .large .s3 => .mate1 (.place .medium .s4)
    | .place .large .s4 => .toChild .r90 22
    | .place .large .s5 => .mate1 (.place .medium .s4)
    | .place .large .s6 => .mate1 (.place .medium .s4)
    | .place .large .s7 => .mate1 (.place .medium .s4)
    | .place .small .s1 => .mate1 (.place .medium .s4)
    | .place .small .s2 => .mate1 (.place .medium .s4)
    | .place .small .s3 => .mate1 (.place .medium .s4)
    | .place .small .s4 => .mate1 (.place .medium .s4)
    | .place .small .s5 => .mate1 (.place .medium .s4)
    | .place .small .s6 => .mate1 (.place .medium .s4)
    | .place .small .s7 => .mate1 (.place .medium .s4)
    | _ => .mate1 (.place .small .s0)

private def node39 : CertNode where
  state := { c1 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c7 := { m := .p2 } }
  move := .slide .s4 .s7
  witness
    | .place .large .s0 => .mate1 (.place .medium .s4)
    | .place .large .s2 => .mate1 (.place .medium .s4)
    | .place .large .s3 => .mate1 (.place .medium .s4)
    | .place .large .s4 => .toChild .r90 29
    | .place .large .s5 => .mate1 (.place .medium .s4)
    | .place .large .s6 => .mate1 (.place .medium .s4)
    | .place .large .s8 => .mate1 (.place .medium .s4)
    | .place .small .s0 => .mate1 (.place .medium .s4)
    | .place .small .s2 => .mate1 (.place .medium .s4)
    | .place .small .s3 => .mate1 (.place .medium .s4)
    | .place .small .s4 => .mate1 (.place .medium .s4)
    | .place .small .s5 => .mate1 (.place .medium .s4)
    | .place .small .s6 => .mate1 (.place .medium .s4)
    | .place .small .s8 => .mate1 (.place .medium .s4)
    | _ => .mate1 (.place .small .s0)

private def node40 : CertNode where
  state := { c0 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c8 := { s := .p2, l := .p2 } }
  move := .place .medium .s1
  witness
    | .place .large .s1 => .toChild .e 31
    | .place .large .s2 => .mate1 (.place .medium .s7)
    | .place .large .s3 => .mate1 (.place .medium .s2)
    | .place .large .s5 => .mate1 (.place .medium .s2)
    | .place .large .s6 => .mate1 (.place .medium .s2)
    | .place .large .s7 => .mate1 (.place .medium .s2)
    | .place .medium .s2 => .mate1 (.place .medium .s7)
    | .place .medium .s3 => .mate1 (.place .medium .s2)
    | .place .medium .s5 => .mate1 (.place .medium .s2)
    | .place .medium .s6 => .mate1 (.place .medium .s2)
    | .place .medium .s7 => .mate1 (.place .medium .s2)
    | .place .small .s2 => .mate1 (.place .medium .s2)
    | .place .small .s3 => .mate1 (.place .medium .s2)
    | .place .small .s5 => .mate1 (.place .medium .s2)
    | .place .small .s6 => .mate1 (.place .medium .s2)
    | .place .small .s7 => .mate1 (.place .medium .s2)
    | .slide .s8 .s1 => .mate1 (.place .medium .s8)
    | .slide .s8 .s2 => .mate1 (.place .medium .s7)
    | .slide .s8 .s3 => .mate1 (.place .medium .s2)
    | .slide .s8 .s5 => .mate1 (.place .medium .s2)
    | .slide .s8 .s6 => .mate1 (.place .medium .s2)
    | .slide .s8 .s7 => .mate1 (.place .medium .s2)
    | _ => .mate1 (.place .small .s0)

private def node41 : CertNode where
  state := { c0 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c8 := { s := .p2, m := .p2 } }
  move := .slide .s4 .s8
  witness
    | .place .large .s1 => .mate1 (.place .medium .s4)
    | .place .large .s2 => .mate1 (.place .medium .s4)
    | .place .large .s3 => .mate1 (.place .medium .s4)
    | .place .large .s4 => .toChild .r270 32
    | .place .large .s5 => .mate1 (.place .medium .s4)
    | .place .large .s6 => .mate1 (.place .medium .s4)
    | .place .large .s7 => .mate1 (.place .medium .s4)
    | .place .small .s1 => .mate1 (.place .medium .s4)
    | .place .small .s2 => .mate1 (.place .medium .s4)
    | .place .small .s3 => .mate1 (.place .medium .s4)
    | .place .small .s4 => .mate1 (.place .medium .s4)
    | .place .small .s5 => .mate1 (.place .medium .s4)
    | .place .small .s6 => .mate1 (.place .medium .s4)
    | .place .small .s7 => .mate1 (.place .medium .s4)
    | _ => .mate1 (.place .small .s0)

private def node42 : CertNode where
  state := { c1 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c7 := { s := .p2, l := .p2 } }
  move := .place .medium .s0
  witness
    | .place .large .s0 => .toChild .e 34
    | .place .large .s2 => .mate1 (.place .medium .s8)
    | .place .large .s3 => .mate1 (.place .medium .s2)
    | .place .large .s5 => .mate1 (.place .medium .s2)
    | .place .large .s6 => .mate1 (.place .medium .s2)
    | .place .large .s8 => .mate1 (.place .medium .s2)
    | .place .medium .s2 => .mate1 (.place .medium .s8)
    | .place .medium .s3 => .mate1 (.place .medium .s2)
    | .place .medium .s5 => .mate1 (.place .medium .s2)
    | .place .medium .s6 => .mate1 (.place .medium .s2)
    | .place .medium .s8 => .mate1 (.place .medium .s2)
    | .place .small .s2 => .mate1 (.place .medium .s2)
    | .place .small .s3 => .mate1 (.place .medium .s2)
    | .place .small .s5 => .mate1 (.place .medium .s2)
    | .place .small .s6 => .mate1 (.place .medium .s2)
    | .place .small .s8 => .mate1 (.place .medium .s2)
    | .slide .s7 .s0 => .mate1 (.place .medium .s7)
    | .slide .s7 .s2 => .mate1 (.place .medium .s7)
    | .slide .s7 .s3 => .mate1 (.place .medium .s2)
    | .slide .s7 .s5 => .mate1 (.place .medium .s2)
    | .slide .s7 .s6 => .mate1 (.place .medium .s2)
    | .slide .s7 .s8 => .mate1 (.place .medium .s2)
    | _ => .mate1 (.place .small .s0)

private def node43 : CertNode where
  state := { c1 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c7 := { s := .p2, m := .p2 } }
  move := .slide .s4 .s7
  witness
    | .place .large .s0 => .mate1 (.place .medium .s4)
    | .place .large .s2 => .mate1 (.place .medium .s4)
    | .place .large .s3 => .mate1 (.place .medium .s4)
    | .place .large .s4 => .toChild .r90 35
    | .place .large .s5 => .mate1 (.place .medium .s4)
    | .place .large .s6 => .mate1 (.place .medium .s4)
    | .place .large .s8 => .mate1 (.place .medium .s4)
    | .place .small .s0 => .mate1 (.place .medium .s4)
    | .place .small .s2 => .mate1 (.place .medium .s4)
    | .place .small .s3 => .mate1 (.place .medium .s4)
    | .place .small .s4 => .mate1 (.place .medium .s4)
    | .place .small .s5 => .mate1 (.place .medium .s4)
    | .place .small .s6 => .mate1 (.place .medium .s4)
    | .place .small .s8 => .mate1 (.place .medium .s4)
    | _ => .mate1 (.place .small .s0)

private def node44 : CertNode where
  state := { c0 := { l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } }
  move := .slide .s0 .s8
  witness
    | .place .large .s0 => .toChild .fd2 20
    | .place .large .s1 => .mate1 (.place .medium .s0)
    | .place .large .s3 => .mate1 (.place .medium .s0)
    | .place .large .s5 => .mate1 (.place .medium .s0)
    | .place .large .s6 => .mate1 (.place .medium .s0)
    | .place .large .s7 => .mate1 (.place .medium .s0)
    | .place .medium .s0 => .toChild .fd2 36
    | .place .medium .s1 => .mate1 (.place .medium .s0)
    | .place .medium .s3 => .mate1 (.place .medium .s0)
    | .place .medium .s5 => .mate1 (.place .medium .s0)
    | .place .medium .s6 => .mate1 (.place .medium .s0)
    | .place .medium .s7 => .mate1 (.place .medium .s0)
    | .place .small .s0 => .mate1 (.place .medium .s0)
    | .place .small .s1 => .mate1 (.place .medium .s0)
    | .place .small .s3 => .mate1 (.place .medium .s0)
    | .place .small .s5 => .mate1 (.place .medium .s0)
    | .place .small .s6 => .mate1 (.place .medium .s0)
    | .place .small .s7 => .mate1 (.place .medium .s0)
    | .slide .s2 .s0 => .toChild .r180 23
    | .slide .s2 .s1 => .mate1 (.place .medium .s0)
    | .slide .s2 .s3 => .mate1 (.place .medium .s0)
    | .slide .s2 .s5 => .mate1 (.place .medium .s0)
    | .slide .s2 .s6 => .mate1 (.place .medium .s0)
    | .slide .s2 .s7 => .mate1 (.place .medium .s0)
    | _ => .mate1 (.place .small .s0)

private def node45 : CertNode where
  state := { c0 := { l := .p1 }, c1 := { l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } }
  move := .slide .s0 .s8
  witness
    | .place .large .s0 => .toChild .fd2 26
    | .place .large .s2 => .mate1 (.place .medium .s0)
    | .place .large .s3 => .mate1 (.place .medium .s0)
    | .place .large .s5 => .mate1 (.place .medium .s0)
    | .place .large .s6 => .mate1 (.place .medium .s0)
    | .place .large .s7 => .mate1 (.place .medium .s0)
    | .place .medium .s0 => .toChild .fd2 37
    | .place .medium .s2 => .mate1 (.place .medium .s0)
    | .place .medium .s3 => .mate1 (.place .medium .s0)
    | .place .medium .s5 => .mate1 (.place .medium .s0)
    | .place .medium .s6 => .mate1 (.place .medium .s0)
    | .place .medium .s7 => .mate1 (.place .medium .s0)
    | .place .small .s0 => .mate1 (.place .medium .s0)
    | .place .small .s2 => .mate1 (.place .medium .s0)
    | .place .small .s3 => .mate1 (.place .medium .s0)
    | .place .small .s5 => .mate1 (.place .medium .s0)
    | .place .small .s6 => .mate1 (.place .medium .s0)
    | .place .small .s7 => .mate1 (.place .medium .s0)
    | .slide .s1 .s0 => .toChild .r180 23
    | .slide .s1 .s2 => .mate1 (.place .medium .s0)
    | .slide .s1 .s3 => .mate1 (.place .medium .s0)
    | .slide .s1 .s5 => .mate1 (.place .medium .s0)
    | .slide .s1 .s6 => .mate1 (.place .medium .s0)
    | .slide .s1 .s7 => .mate1 (.place .medium .s0)
    | _ => .mate1 (.place .small .s0)

private def node46 : CertNode where
  state := { c0 := { m := .p2 }, c4 := { l := .p1 } }
  move := .place .large .s0
  witness
    | .place .large .s1 => .mate1 (.place .medium .s8)
    | .place .large .s2 => .mate1 (.place .medium .s8)
    | .place .large .s3 => .mate1 (.place .medium .s8)
    | .place .large .s5 => .mate1 (.place .medium .s8)
    | .place .large .s6 => .mate1 (.place .medium .s8)
    | .place .large .s7 => .mate1 (.place .medium .s8)
    | .place .large .s8 => .toChild .e 23
    | .place .medium .s1 => .mate1 (.place .medium .s8)
    | .place .medium .s2 => .mate1 (.place .medium .s8)
    | .place .medium .s3 => .mate1 (.place .medium .s8)
    | .place .medium .s5 => .mate1 (.place .medium .s8)
    | .place .medium .s6 => .mate1 (.place .medium .s8)
    | .place .medium .s7 => .mate1 (.place .medium .s8)
    | .place .medium .s8 => .toChild .e 38
    | .place .small .s1 => .mate1 (.place .medium .s8)
    | .place .small .s2 => .mate1 (.place .medium .s8)
    | .place .small .s3 => .mate1 (.place .medium .s8)
    | .place .small .s5 => .mate1 (.place .medium .s8)
    | .place .small .s6 => .mate1 (.place .medium .s8)
    | .place .small .s7 => .mate1 (.place .medium .s8)
    | .place .small .s8 => .mate1 (.place .medium .s8)
    | _ => .mate1 (.place .small .s0)

private def node47 : CertNode where
  state := { c1 := { m := .p2 }, c4 := { l := .p1 } }
  move := .place .large .s1
  witness
    | .place .large .s0 => .mate1 (.place .medium .s7)
    | .place .large .s2 => .mate1 (.place .medium .s7)
    | .place .large .s3 => .mate1 (.place .medium .s7)
    | .place .large .s5 => .mate1 (.place .medium .s7)
    | .place .large .s6 => .mate1 (.place .medium .s7)
    | .place .large .s7 => .toChild .e 28
    | .place .large .s8 => .mate1 (.place .medium .s7)
    | .place .medium .s0 => .mate1 (.place .medium .s7)
    | .place .medium .s2 => .mate1 (.place .medium .s7)
    | .place .medium .s3 => .mate1 (.place .medium .s7)
    | .place .medium .s5 => .mate1 (.place .medium .s7)
    | .place .medium .s6 => .mate1 (.place .medium .s7)
    | .place .medium .s7 => .toChild .e 39
    | .place .medium .s8 => .mate1 (.place .medium .s7)
    | .place .small .s0 => .mate1 (.place .medium .s7)
    | .place .small .s2 => .mate1 (.place .medium .s7)
    | .place .small .s3 => .mate1 (.place .medium .s7)
    | .place .small .s5 => .mate1 (.place .medium .s7)
    | .place .small .s6 => .mate1 (.place .medium .s7)
    | .place .small .s7 => .mate1 (.place .medium .s7)
    | .place .small .s8 => .mate1 (.place .medium .s7)
    | _ => .mate1 (.place .small .s0)

private def node48 : CertNode where
  state := { c0 := { s := .p2, l := .p1 }, c4 := { l := .p1 }, c8 := { m := .p2 } }
  move := .slide .s0 .s8
  witness
    | .place .large .s0 => .toChild .r180 40
    | .place .large .s1 => .mate1 (.place .medium .s0)
    | .place .large .s2 => .mate1 (.place .medium .s0)
    | .place .large .s3 => .mate1 (.place .medium .s0)
    | .place .large .s5 => .mate1 (.place .medium .s0)
    | .place .large .s6 => .mate1 (.place .medium .s0)
    | .place .large .s7 => .mate1 (.place .medium .s0)
    | .place .medium .s0 => .toChild .r180 41
    | .place .medium .s1 => .mate1 (.place .medium .s0)
    | .place .medium .s2 => .mate1 (.place .medium .s0)
    | .place .medium .s3 => .mate1 (.place .medium .s0)
    | .place .medium .s5 => .mate1 (.place .medium .s0)
    | .place .medium .s6 => .mate1 (.place .medium .s0)
    | .place .medium .s7 => .mate1 (.place .medium .s0)
    | .place .small .s1 => .mate1 (.place .medium .s0)
    | .place .small .s2 => .mate1 (.place .medium .s0)
    | .place .small .s3 => .mate1 (.place .medium .s0)
    | .place .small .s5 => .mate1 (.place .medium .s0)
    | .place .small .s6 => .mate1 (.place .medium .s0)
    | .place .small .s7 => .mate1 (.place .medium .s0)
    | .slide .s0 .s1 => .mate1 (.place .medium .s0)
    | .slide .s0 .s2 => .mate1 (.place .medium .s0)
    | .slide .s0 .s3 => .mate1 (.place .medium .s0)
    | .slide .s0 .s5 => .mate1 (.place .medium .s0)
    | .slide .s0 .s6 => .mate1 (.place .medium .s0)
    | .slide .s0 .s7 => .mate1 (.place .medium .s0)
    | _ => .mate1 (.place .small .s0)

private def node49 : CertNode where
  state := { c1 := { s := .p2, l := .p1 }, c4 := { l := .p1 }, c7 := { m := .p2 } }
  move := .slide .s1 .s7
  witness
    | .place .large .s0 => .mate1 (.place .medium .s1)
    | .place .large .s1 => .toChild .r180 42
    | .place .large .s2 => .mate1 (.place .medium .s1)
    | .place .large .s3 => .mate1 (.place .medium .s1)
    | .place .large .s5 => .mate1 (.place .medium .s1)
    | .place .large .s6 => .mate1 (.place .medium .s1)
    | .place .large .s8 => .mate1 (.place .medium .s1)
    | .place .medium .s0 => .mate1 (.place .medium .s1)
    | .place .medium .s1 => .toChild .r180 43
    | .place .medium .s2 => .mate1 (.place .medium .s1)
    | .place .medium .s3 => .mate1 (.place .medium .s1)
    | .place .medium .s5 => .mate1 (.place .medium .s1)
    | .place .medium .s6 => .mate1 (.place .medium .s1)
    | .place .medium .s8 => .mate1 (.place .medium .s1)
    | .place .small .s0 => .mate1 (.place .medium .s1)
    | .place .small .s2 => .mate1 (.place .medium .s1)
    | .place .small .s3 => .mate1 (.place .medium .s1)
    | .place .small .s5 => .mate1 (.place .medium .s1)
    | .place .small .s6 => .mate1 (.place .medium .s1)
    | .place .small .s8 => .mate1 (.place .medium .s1)
    | .slide .s1 .s0 => .mate1 (.place .medium .s1)
    | .slide .s1 .s2 => .mate1 (.place .medium .s1)
    | .slide .s1 .s3 => .mate1 (.place .medium .s1)
    | .slide .s1 .s5 => .mate1 (.place .medium .s1)
    | .slide .s1 .s6 => .mate1 (.place .medium .s1)
    | .slide .s1 .s8 => .mate1 (.place .medium .s1)
    | _ => .mate1 (.place .small .s0)

private def node50 : CertNode where
  state := { c0 := { l := .p2 }, c4 := { l := .p1 } }
  move := .place .large .s2
  witness
    | .place .large .s1 => .mate1 (.place .medium .s6)
    | .place .large .s3 => .mate1 (.place .medium .s6)
    | .place .large .s5 => .mate1 (.place .medium .s6)
    | .place .large .s6 => .toChild .fh 19
    | .place .large .s7 => .mate1 (.place .medium .s6)
    | .place .large .s8 => .mate1 (.place .medium .s6)
    | .place .medium .s1 => .mate1 (.place .medium .s6)
    | .place .medium .s3 => .mate1 (.place .medium .s6)
    | .place .medium .s5 => .mate1 (.place .medium .s6)
    | .place .medium .s6 => .toChild .fh 44
    | .place .medium .s7 => .mate1 (.place .medium .s6)
    | .place .medium .s8 => .mate1 (.place .medium .s6)
    | .place .small .s1 => .mate1 (.place .medium .s6)
    | .place .small .s3 => .mate1 (.place .medium .s6)
    | .place .small .s5 => .mate1 (.place .medium .s6)
    | .place .small .s6 => .mate1 (.place .medium .s6)
    | .place .small .s7 => .mate1 (.place .medium .s6)
    | .place .small .s8 => .mate1 (.place .medium .s6)
    | .slide .s0 .s1 => .mate1 (.place .medium .s6)
    | .slide .s0 .s3 => .mate1 (.place .medium .s6)
    | .slide .s0 .s5 => .mate1 (.place .medium .s6)
    | .slide .s0 .s6 => .toChild .r270 24
    | .slide .s0 .s7 => .mate1 (.place .medium .s6)
    | .slide .s0 .s8 => .mate1 (.place .medium .s6)
    | _ => .mate1 (.place .small .s0)

private def node51 : CertNode where
  state := { c1 := { l := .p2 }, c4 := { l := .p1 } }
  move := .place .large .s0
  witness
    | .place .large .s2 => .mate1 (.place .medium .s8)
    | .place .large .s3 => .mate1 (.place .medium .s8)
    | .place .large .s5 => .mate1 (.place .medium .s8)
    | .place .large .s6 => .mate1 (.place .medium .s8)
    | .place .large .s7 => .mate1 (.place .medium .s8)
    | .place .large .s8 => .toChild .e 25
    | .place .medium .s2 => .mate1 (.place .medium .s8)
    | .place .medium .s3 => .mate1 (.place .medium .s8)
    | .place .medium .s5 => .mate1 (.place .medium .s8)
    | .place .medium .s6 => .mate1 (.place .medium .s8)
    | .place .medium .s7 => .mate1 (.place .medium .s8)
    | .place .medium .s8 => .toChild .e 45
    | .place .small .s2 => .mate1 (.place .medium .s8)
    | .place .small .s3 => .mate1 (.place .medium .s8)
    | .place .small .s5 => .mate1 (.place .medium .s8)
    | .place .small .s6 => .mate1 (.place .medium .s8)
    | .place .small .s7 => .mate1 (.place .medium .s8)
    | .place .small .s8 => .mate1 (.place .medium .s8)
    | .slide .s1 .s2 => .mate1 (.place .medium .s8)
    | .slide .s1 .s3 => .mate1 (.place .medium .s8)
    | .slide .s1 .s5 => .mate1 (.place .medium .s8)
    | .slide .s1 .s6 => .mate1 (.place .medium .s8)
    | .slide .s1 .s7 => .mate1 (.place .medium .s8)
    | .slide .s1 .s8 => .toChild .e 24
    | _ => .mate1 (.place .small .s0)

private def node52 : CertNode where
  state := { c0 := { s := .p2 }, c4 := { l := .p1 } }
  move := .place .large .s0
  witness
    | .place .large .s1 => .mate1 (.place .medium .s8)
    | .place .large .s2 => .mate1 (.place .medium .s8)
    | .place .large .s3 => .mate1 (.place .medium .s8)
    | .place .large .s5 => .mate1 (.place .medium .s8)
    | .place .large .s6 => .mate1 (.place .medium .s8)
    | .place .large .s7 => .mate1 (.place .medium .s8)
    | .place .large .s8 => .toChild .e 30
    | .place .medium .s1 => .mate1 (.place .medium .s8)
    | .place .medium .s2 => .mate1 (.place .medium .s8)
    | .place .medium .s3 => .mate1 (.place .medium .s8)
    | .place .medium .s5 => .mate1 (.place .medium .s8)
    | .place .medium .s6 => .mate1 (.place .medium .s8)
    | .place .medium .s7 => .mate1 (.place .medium .s8)
    | .place .medium .s8 => .toChild .e 48
    | .place .small .s1 => .mate1 (.place .medium .s8)
    | .place .small .s2 => .mate1 (.place .medium .s8)
    | .place .small .s3 => .mate1 (.place .medium .s8)
    | .place .small .s5 => .mate1 (.place .medium .s8)
    | .place .small .s6 => .mate1 (.place .medium .s8)
    | .place .small .s7 => .mate1 (.place .medium .s8)
    | .place .small .s8 => .mate1 (.place .medium .s8)
    | _ => .mate1 (.place .small .s0)

private def node53 : CertNode where
  state := { c1 := { s := .p2 }, c4 := { l := .p1 } }
  move := .place .large .s1
  witness
    | .place .large .s0 => .mate1 (.place .medium .s7)
    | .place .large .s2 => .mate1 (.place .medium .s7)
    | .place .large .s3 => .mate1 (.place .medium .s7)
    | .place .large .s5 => .mate1 (.place .medium .s7)
    | .place .large .s6 => .mate1 (.place .medium .s7)
    | .place .large .s7 => .toChild .e 33
    | .place .large .s8 => .mate1 (.place .medium .s7)
    | .place .medium .s0 => .mate1 (.place .medium .s7)
    | .place .medium .s2 => .mate1 (.place .medium .s7)
    | .place .medium .s3 => .mate1 (.place .medium .s7)
    | .place .medium .s5 => .mate1 (.place .medium .s7)
    | .place .medium .s6 => .mate1 (.place .medium .s7)
    | .place .medium .s7 => .toChild .e 49
    | .place .medium .s8 => .mate1 (.place .medium .s7)
    | .place .small .s0 => .mate1 (.place .medium .s7)
    | .place .small .s2 => .mate1 (.place .medium .s7)
    | .place .small .s3 => .mate1 (.place .medium .s7)
    | .place .small .s5 => .mate1 (.place .medium .s7)
    | .place .small .s6 => .mate1 (.place .medium .s7)
    | .place .small .s7 => .mate1 (.place .medium .s7)
    | .place .small .s8 => .mate1 (.place .medium .s7)
    | _ => .mate1 (.place .small .s0)

private def node54 : CertNode where
  state := initialBoard
  move := .place .large .s4
  witness
    | .place .large .s0 => .toChild .e 50
    | .place .large .s1 => .toChild .e 51
    | .place .large .s2 => .toChild .r270 50
    | .place .large .s3 => .toChild .r90 51
    | .place .large .s5 => .toChild .r270 51
    | .place .large .s6 => .toChild .r90 50
    | .place .large .s7 => .toChild .r180 51
    | .place .large .s8 => .toChild .r180 50
    | .place .medium .s0 => .toChild .e 46
    | .place .medium .s1 => .toChild .e 47
    | .place .medium .s2 => .toChild .r270 46
    | .place .medium .s3 => .toChild .r90 47
    | .place .medium .s5 => .toChild .r270 47
    | .place .medium .s6 => .toChild .r90 46
    | .place .medium .s7 => .toChild .r180 47
    | .place .medium .s8 => .toChild .r180 46
    | .place .small .s0 => .toChild .e 52
    | .place .small .s1 => .toChild .e 53
    | .place .small .s2 => .toChild .r270 52
    | .place .small .s3 => .toChild .r90 53
    | .place .small .s5 => .toChild .r270 53
    | .place .small .s6 => .toChild .r90 52
    | .place .small .s7 => .toChild .r180 53
    | .place .small .s8 => .toChild .r180 52
    | _ => .mate1 (.place .small .s0)

private def layer3Nodes : List CertNode := [node0, node1, node2, node3, node4, node5, node6, node7, node8, node9, node10, node11, node12, node13, node14, node15, node16, node17, node18]
private def statesUpTo3 : List Board := layer3Nodes.map CertNode.state

private theorem check_node0 : checkNode gobbletD4Symmetry node0.state node0.move [] node0.witness = true := by decide
private theorem check_node1 : checkNode gobbletD4Symmetry node1.state node1.move [] node1.witness = true := by decide
private theorem check_node2 : checkNode gobbletD4Symmetry node2.state node2.move [] node2.witness = true := by decide
private theorem check_node3 : checkNode gobbletD4Symmetry node3.state node3.move [] node3.witness = true := by decide
private theorem check_node4 : checkNode gobbletD4Symmetry node4.state node4.move [] node4.witness = true := by decide
private theorem check_node5 : checkNode gobbletD4Symmetry node5.state node5.move [] node5.witness = true := by decide
private theorem check_node6 : checkNode gobbletD4Symmetry node6.state node6.move [] node6.witness = true := by decide
private theorem check_node7 : checkNode gobbletD4Symmetry node7.state node7.move [] node7.witness = true := by decide
private theorem check_node8 : checkNode gobbletD4Symmetry node8.state node8.move [] node8.witness = true := by decide
private theorem check_node9 : checkNode gobbletD4Symmetry node9.state node9.move [] node9.witness = true := by decide
private theorem check_node10 : checkNode gobbletD4Symmetry node10.state node10.move [] node10.witness = true := by decide
private theorem check_node11 : checkNode gobbletD4Symmetry node11.state node11.move [] node11.witness = true := by decide
private theorem check_node12 : checkNode gobbletD4Symmetry node12.state node12.move [] node12.witness = true := by decide
private theorem check_node13 : checkNode gobbletD4Symmetry node13.state node13.move [] node13.witness = true := by decide
private theorem check_node14 : checkNode gobbletD4Symmetry node14.state node14.move [] node14.witness = true := by decide
private theorem check_node15 : checkNode gobbletD4Symmetry node15.state node15.move [] node15.witness = true := by decide
private theorem check_node16 : checkNode gobbletD4Symmetry node16.state node16.move [] node16.witness = true := by decide
private theorem check_node17 : checkNode gobbletD4Symmetry node17.state node17.move [] node17.witness = true := by decide
private theorem check_node18 : checkNode gobbletD4Symmetry node18.state node18.move [] node18.witness = true := by decide

private theorem winsIn_upTo3 : ∀ c ∈ statesUpTo3, WinsIn gobbletGame 3 c := by
  have h0 : ∀ c ∈ ([] : List Board), WinsIn gobbletGame 1 c := fun _ h => by cases h
  have hall : layer3Nodes.all (fun n => checkNode gobbletD4Symmetry n.state n.move [] n.witness) = true := by
    simp only [layer3Nodes, List.all_cons, List.all_nil, Bool.and_true, check_node0, check_node1, check_node2, check_node3, check_node4, check_node5, check_node6, check_node7, check_node8, check_node9, check_node10, check_node11, check_node12, check_node13, check_node14, check_node15, check_node16, check_node17, check_node18]
  simpa [statesUpTo3] using winsIn_layer [] h0 layer3Nodes hall

private def layer5Nodes : List CertNode := [node19, node20, node21, node22, node23, node24, node25, node26, node27, node28, node29, node30, node31, node32, node33, node34, node35]
private def statesUpTo5 : List Board := statesUpTo3 ++ layer5Nodes.map CertNode.state

private theorem check_node19 : checkNode gobbletD4Symmetry node19.state node19.move statesUpTo3 node19.witness = true := by decide
private theorem check_node20 : checkNode gobbletD4Symmetry node20.state node20.move statesUpTo3 node20.witness = true := by decide
private theorem check_node21 : checkNode gobbletD4Symmetry node21.state node21.move statesUpTo3 node21.witness = true := by decide
private theorem check_node22 : checkNode gobbletD4Symmetry node22.state node22.move statesUpTo3 node22.witness = true := by decide
private theorem check_node23 : checkNode gobbletD4Symmetry node23.state node23.move statesUpTo3 node23.witness = true := by decide
private theorem check_node24 : checkNode gobbletD4Symmetry node24.state node24.move statesUpTo3 node24.witness = true := by decide
private theorem check_node25 : checkNode gobbletD4Symmetry node25.state node25.move statesUpTo3 node25.witness = true := by decide
private theorem check_node26 : checkNode gobbletD4Symmetry node26.state node26.move statesUpTo3 node26.witness = true := by decide
private theorem check_node27 : checkNode gobbletD4Symmetry node27.state node27.move statesUpTo3 node27.witness = true := by decide
private theorem check_node28 : checkNode gobbletD4Symmetry node28.state node28.move statesUpTo3 node28.witness = true := by decide
private theorem check_node29 : checkNode gobbletD4Symmetry node29.state node29.move statesUpTo3 node29.witness = true := by decide
private theorem check_node30 : checkNode gobbletD4Symmetry node30.state node30.move statesUpTo3 node30.witness = true := by decide
private theorem check_node31 : checkNode gobbletD4Symmetry node31.state node31.move statesUpTo3 node31.witness = true := by decide
private theorem check_node32 : checkNode gobbletD4Symmetry node32.state node32.move statesUpTo3 node32.witness = true := by decide
private theorem check_node33 : checkNode gobbletD4Symmetry node33.state node33.move statesUpTo3 node33.witness = true := by decide
private theorem check_node34 : checkNode gobbletD4Symmetry node34.state node34.move statesUpTo3 node34.witness = true := by decide
private theorem check_node35 : checkNode gobbletD4Symmetry node35.state node35.move statesUpTo3 node35.witness = true := by decide

private theorem winsIn_upTo5 : ∀ c ∈ statesUpTo5, WinsIn gobbletGame 5 c := by
  have hall : layer5Nodes.all (fun n => checkNode gobbletD4Symmetry n.state n.move statesUpTo3 n.witness) = true := by
    simp only [layer5Nodes, List.all_cons, List.all_nil, Bool.and_true, check_node19, check_node20, check_node21, check_node22, check_node23, check_node24, check_node25, check_node26, check_node27, check_node28, check_node29, check_node30, check_node31, check_node32, check_node33, check_node34, check_node35]
  exact winsIn_layer statesUpTo3 winsIn_upTo3 layer5Nodes hall

private def layer7Nodes : List CertNode := [node36, node37, node38, node39, node40, node41, node42, node43]
private def statesUpTo7 : List Board := statesUpTo5 ++ layer7Nodes.map CertNode.state

private theorem check_node36 : checkNode gobbletD4Symmetry node36.state node36.move statesUpTo5 node36.witness = true := by decide
private theorem check_node37 : checkNode gobbletD4Symmetry node37.state node37.move statesUpTo5 node37.witness = true := by decide
private theorem check_node38 : checkNode gobbletD4Symmetry node38.state node38.move statesUpTo5 node38.witness = true := by decide
private theorem check_node39 : checkNode gobbletD4Symmetry node39.state node39.move statesUpTo5 node39.witness = true := by decide
private theorem check_node40 : checkNode gobbletD4Symmetry node40.state node40.move statesUpTo5 node40.witness = true := by decide
private theorem check_node41 : checkNode gobbletD4Symmetry node41.state node41.move statesUpTo5 node41.witness = true := by decide
private theorem check_node42 : checkNode gobbletD4Symmetry node42.state node42.move statesUpTo5 node42.witness = true := by decide
private theorem check_node43 : checkNode gobbletD4Symmetry node43.state node43.move statesUpTo5 node43.witness = true := by decide

private theorem winsIn_upTo7 : ∀ c ∈ statesUpTo7, WinsIn gobbletGame 7 c := by
  have hall : layer7Nodes.all (fun n => checkNode gobbletD4Symmetry n.state n.move statesUpTo5 n.witness) = true := by
    simp only [layer7Nodes, List.all_cons, List.all_nil, Bool.and_true, check_node36, check_node37, check_node38, check_node39, check_node40, check_node41, check_node42, check_node43]
  exact winsIn_layer statesUpTo5 winsIn_upTo5 layer7Nodes hall

private def layer9Nodes : List CertNode := [node44, node45, node46, node47, node48, node49]
private def statesUpTo9 : List Board := statesUpTo7 ++ layer9Nodes.map CertNode.state

private theorem check_node44 : checkNode gobbletD4Symmetry node44.state node44.move statesUpTo7 node44.witness = true := by decide
private theorem check_node45 : checkNode gobbletD4Symmetry node45.state node45.move statesUpTo7 node45.witness = true := by decide
private theorem check_node46 : checkNode gobbletD4Symmetry node46.state node46.move statesUpTo7 node46.witness = true := by decide
private theorem check_node47 : checkNode gobbletD4Symmetry node47.state node47.move statesUpTo7 node47.witness = true := by decide
private theorem check_node48 : checkNode gobbletD4Symmetry node48.state node48.move statesUpTo7 node48.witness = true := by decide
private theorem check_node49 : checkNode gobbletD4Symmetry node49.state node49.move statesUpTo7 node49.witness = true := by decide

private theorem winsIn_upTo9 : ∀ c ∈ statesUpTo9, WinsIn gobbletGame 9 c := by
  have hall : layer9Nodes.all (fun n => checkNode gobbletD4Symmetry n.state n.move statesUpTo7 n.witness) = true := by
    simp only [layer9Nodes, List.all_cons, List.all_nil, Bool.and_true, check_node44, check_node45, check_node46, check_node47, check_node48, check_node49]
  exact winsIn_layer statesUpTo7 winsIn_upTo7 layer9Nodes hall

private def layer11Nodes : List CertNode := [node50, node51, node52, node53]
private def statesUpTo11 : List Board := statesUpTo9 ++ layer11Nodes.map CertNode.state

private theorem check_node50 : checkNode gobbletD4Symmetry node50.state node50.move statesUpTo9 node50.witness = true := by decide
private theorem check_node51 : checkNode gobbletD4Symmetry node51.state node51.move statesUpTo9 node51.witness = true := by decide
private theorem check_node52 : checkNode gobbletD4Symmetry node52.state node52.move statesUpTo9 node52.witness = true := by decide
private theorem check_node53 : checkNode gobbletD4Symmetry node53.state node53.move statesUpTo9 node53.witness = true := by decide

private theorem winsIn_upTo11 : ∀ c ∈ statesUpTo11, WinsIn gobbletGame 11 c := by
  have hall : layer11Nodes.all (fun n => checkNode gobbletD4Symmetry n.state n.move statesUpTo9 n.witness) = true := by
    simp only [layer11Nodes, List.all_cons, List.all_nil, Bool.and_true, check_node50, check_node51, check_node52, check_node53]
  exact winsIn_layer statesUpTo9 winsIn_upTo9 layer11Nodes hall

private def layer13Nodes : List CertNode := [node54]
private def statesUpTo13 : List Board := statesUpTo11 ++ layer13Nodes.map CertNode.state

private theorem check_node54 : checkNode gobbletD4Symmetry node54.state node54.move statesUpTo11 node54.witness = true := by decide

private theorem winsIn_upTo13 : ∀ c ∈ statesUpTo13, WinsIn gobbletGame 13 c := by
  have hall : layer13Nodes.all (fun n => checkNode gobbletD4Symmetry n.state n.move statesUpTo11 n.witness) = true := by
    simp only [layer13Nodes, List.all_cons, List.all_nil, Bool.and_true, check_node54]
  exact winsIn_layer statesUpTo11 winsIn_upTo11 layer13Nodes hall

end Games.GobbletGobblers.Strategy

namespace Games.GobbletGobblers

open GameTheory

/-- **Main Theorem (First-Player Forced Win in Gobblet Gobblers)**:
Starting from the empty 3×3 board (`initialBoard`), Player 1 has a forced winning
strategy guaranteeing victory within at most **13 plies** (7 Player 1 moves,
6 Player 2 moves), opening with **Large → Center (`Square.s4`)**. -/
theorem first_player_wins : WinsIn gobbletGame 13 initialBoard := by
  have hmem : initialBoard ∈ Strategy.statesUpTo13 := by
    simp [Strategy.statesUpTo13, Strategy.layer13Nodes, Strategy.node54]
  exact Strategy.winsIn_upTo13 initialBoard hmem

end Games.GobbletGobblers
