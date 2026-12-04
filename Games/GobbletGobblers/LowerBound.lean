/-
# Gobblet Gobblers: Machine-Checked Lower Bound (`¬ WinsIn gobbletGame 11 initialBoard`)

This module contains a **100% kernel-verified** proof that Player 1 **cannot** force
a win in 11 or fewer plies from the empty board (`initialBoard`).

Combined with `Games.GobbletGobblers.first_player_wins : WinsIn gobbletGame 13 initialBoard`,
this proves that **13 plies (7 Player 1 moves, 6 Player 2 moves) is the exact minimum
forced-win length** in Gobblet Gobblers!

## Certificate Summary (Zero `sorry`, Zero `native_decide`, Zero Extra Axioms)
- Total canonical defense DAG states: **924 non-leaf + 747 depth-1 leaves = 1671 states**
  - Layer 11 (root `initialBoard`): 1
  - Layer 9 (after all 9 canonical openings): 9
  - Layer 7: 84
  - Layer 5: 258
  - Layer 3: 572
  - Layer 1 (no immediate mate-in-1): 747
- Every state is stored in a balanced `GameTheory.BinTree` for `O(log n)` structural
  lookup in Lean's kernel, with parallel-compiled submodules across layers.
-/

import Games.GobbletGobblers.Strategy
import Games.GobbletGobblers.LowerBound.Layer7

namespace Games.GobbletGobblers.LowerBound

open GameTheory

private def w9_0 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .large .s1) .e (.L (.L (.L (.L (.L (.R .stop))))))
  | .place .large .s3 => .toChild (.place .medium .s6) .fd1 (.L (.L (.L (.L (.L (.L .stop))))))
  | .place .large .s5 => .toChild (.place .large .s2) .fh (.L (.L (.L (.L (.R (.L .stop))))))
  | .place .large .s6 => .toChild (.place .large .s3) .r90 (.L (.L (.L (.L (.L (.R .stop))))))
  | .place .large .s7 => .toChild (.place .large .s6) .r90 (.L (.L (.L (.L (.R (.L .stop))))))
  | .place .large .s8 => .toChild (.place .medium .s6) .r90 (.L (.L (.L (.L (.R (.R .stop))))))
  | .place .medium .s1 => .toChild (.place .large .s1) .e (.L (.L (.L (.R (.L (.L .stop))))))
  | .place .medium .s2 => .toChild (.place .large .s2) .e (.L (.L (.L (.R (.L (.R .stop))))))
  | .place .medium .s3 => .toChild (.place .large .s3) .fd1 (.L (.L (.L (.R (.L (.L .stop))))))
  | .place .medium .s5 => .toChild (.place .large .s5) .fh (.L (.L (.L (.R (.R (.L .stop))))))
  | .place .medium .s6 => .toChild (.place .large .s6) .fd1 (.L (.L (.L (.R (.L (.R .stop))))))
  | .place .medium .s7 => .toChild (.place .large .s7) .r90 (.L (.L (.L (.R (.R (.L .stop))))))
  | .place .medium .s8 => .toChild (.place .large .s8) .r90 (.L (.L (.L (.R (.R (.R .stop))))))
  | .place .small .s1 => .toChild (.place .medium .s1) .e (.L (.L (.R (.L (.L (.L .stop))))))
  | .place .small .s2 => .toChild (.place .medium .s2) .e (.L (.L (.R (.L (.L (.R .stop))))))
  | .place .small .s3 => .toChild (.place .medium .s3) .fd1 (.L (.L (.R (.L (.L (.L .stop))))))
  | .place .small .s5 => .toChild (.place .large .s5) .fh (.L (.L (.R (.L (.R (.L .stop))))))
  | .place .small .s6 => .toChild (.place .medium .s6) .fd1 (.L (.L (.R (.L (.L (.R .stop))))))
  | .place .small .s7 => .toChild (.place .large .s7) .r90 (.L (.L (.R (.L (.R (.L .stop))))))
  | .place .small .s8 => .toChild (.place .large .s8) .r90 (.L (.L (.R (.L (.R (.R .stop))))))
  | .slide .s0 .s1 => .toChild (.place .large .s0) .e (.L (.L (.R (.R (.L (.L .stop))))))
  | .slide .s0 .s2 => .toChild (.place .large .s8) .r270 (.L (.L (.R (.R (.L (.R .stop))))))
  | .slide .s0 .s3 => .toChild (.place .large .s6) .r90 (.L (.L (.R (.R (.L (.L .stop))))))
  | .slide .s0 .s5 => .toChild (.place .large .s2) .r270 (.L (.L (.R (.R (.L (.L .stop))))))
  | .slide .s0 .s6 => .toChild (.place .large .s0) .r90 (.L (.L (.R (.R (.L (.R .stop))))))
  | .slide .s0 .s7 => .toChild (.place .large .s8) .r180 (.L (.L (.R (.R (.L (.L .stop))))))
  | .slide .s0 .s8 => .toChild (.place .large .s6) .r180 (.L (.L (.R (.R (.L (.R .stop))))))
  | _ => .toChild (.place .medium .s2) .e (.L (.L (.L (.L (.L (.L .stop)))))))
private def w9_1 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .medium .s0) .fh (.L (.L (.L (.L (.L (.L .stop))))))
  | .place .large .s3 => .toChild (.place .large .s0) .e (.L (.L (.R (.R (.R (.L .stop))))))
  | .place .large .s5 => .toChild (.place .large .s2) .r270 (.L (.L (.R (.R (.R (.L .stop))))))
  | .place .large .s6 => .toChild (.place .large .s0) .fd1 (.L (.L (.L (.L (.R (.L .stop))))))
  | .place .large .s7 => .toChild (.place .large .s3) .r90 (.L (.L (.R (.R (.R (.R .stop))))))
  | .place .large .s8 => .toChild (.place .large .s2) .r270 (.L (.L (.L (.L (.R (.L .stop))))))
  | .place .medium .s0 => .toChild (.place .large .s0) .e (.L (.R (.L (.L (.L (.L (.L .stop)))))))
  | .place .medium .s2 => .toChild (.place .large .s2) .fh (.L (.R (.L (.L (.L (.L (.L .stop)))))))
  | .place .medium .s3 => .toChild (.place .large .s3) .e (.L (.R (.L (.L (.L (.L (.R .stop)))))))
  | .place .medium .s5 => .toChild (.place .large .s5) .fh (.L (.R (.L (.L (.L (.L (.R .stop)))))))
  | .place .medium .s6 => .toChild (.place .large .s6) .fd1 (.L (.R (.L (.L (.L (.R (.L .stop)))))))
  | .place .medium .s7 => .toChild (.place .large .s7) .r270 (.L (.R (.L (.L (.L (.R (.R .stop)))))))
  | .place .medium .s8 => .toChild (.place .large .s8) .r270 (.L (.R (.L (.L (.L (.R (.L .stop)))))))
  | .place .small .s0 => .toChild (.place .large .s0) .e (.L (.R (.L (.L (.R (.L (.L .stop)))))))
  | .place .small .s2 => .toChild (.place .large .s2) .fh (.L (.R (.L (.L (.R (.L (.L .stop)))))))
  | .place .small .s3 => .toChild (.place .large .s3) .e (.L (.R (.L (.L (.R (.L (.R .stop)))))))
  | .place .small .s5 => .toChild (.place .large .s5) .fh (.L (.R (.L (.L (.R (.L (.R .stop)))))))
  | .place .small .s6 => .toChild (.place .large .s6) .fd1 (.L (.R (.L (.L (.R (.R (.L .stop)))))))
  | .place .small .s7 => .toChild (.place .medium .s7) .r270 (.L (.R (.L (.L (.R (.R (.R .stop)))))))
  | .place .small .s8 => .toChild (.place .large .s8) .r270 (.L (.R (.L (.L (.R (.R (.L .stop)))))))
  | .slide .s1 .s0 => .toChild (.place .large .s2) .e (.L (.L (.R (.R (.L (.R .stop))))))
  | .slide .s1 .s2 => .toChild (.place .large .s8) .r270 (.L (.L (.R (.R (.L (.R .stop))))))
  | .slide .s1 .s3 => .toChild (.place .large .s6) .r90 (.L (.L (.R (.R (.L (.L .stop))))))
  | .slide .s1 .s5 => .toChild (.place .large .s2) .r270 (.L (.L (.R (.R (.L (.L .stop))))))
  | .slide .s1 .s6 => .toChild (.place .large .s0) .r90 (.L (.L (.R (.R (.L (.R .stop))))))
  | .slide .s1 .s7 => .toChild (.place .large .s8) .r180 (.L (.L (.R (.R (.L (.L .stop))))))
  | .slide .s1 .s8 => .toChild (.place .large .s6) .r180 (.L (.L (.R (.R (.L (.R .stop))))))
  | _ => .toChild (.place .medium .s2) .e (.L (.L (.L (.L (.L (.L .stop)))))))
private def w9_2 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .medium .s6) .fh (.L (.R (.L (.R (.L (.L (.R .stop)))))))
  | .place .large .s3 => .toChild (.place .medium .s5) .fd1 (.L (.R (.L (.R (.L (.L (.L .stop)))))))
  | .place .large .s5 => .toChild (.place .medium .s3) .r270 (.L (.R (.L (.R (.L (.R (.L .stop)))))))
  | .place .large .s6 => .toChild (.place .medium .s2) .r90 (.L (.R (.L (.R (.L (.L (.R .stop)))))))
  | .place .large .s7 => .toChild (.place .medium .s1) .fv (.L (.R (.L (.R (.L (.R (.L .stop)))))))
  | .place .large .s8 => .toChild (.place .medium .s2) .fd2 (.L (.R (.L (.R (.L (.R (.R .stop)))))))
  | .place .medium .s1 => .toChild (.place .large .s1) .e (.L (.R (.L (.R (.R (.L (.L .stop)))))))
  | .place .medium .s2 => .toChild (.place .large .s2) .fh (.L (.R (.L (.R (.R (.L (.R .stop)))))))
  | .place .medium .s3 => .toChild (.place .large .s3) .fd1 (.L (.R (.L (.R (.R (.L (.L .stop)))))))
  | .place .medium .s5 => .toChild (.place .large .s5) .r270 (.L (.R (.L (.R (.R (.R (.L .stop)))))))
  | .place .medium .s6 => .toChild (.place .large .s6) .r90 (.L (.R (.L (.R (.R (.L (.R .stop)))))))
  | .place .medium .s7 => .toChild (.place .large .s7) .fv (.L (.R (.L (.R (.R (.R (.L .stop)))))))
  | .place .medium .s8 => .toChild (.place .large .s8) .r180 (.L (.R (.L (.R (.R (.R (.R .stop)))))))
  | .place .small .s1 => .toChild (.place .medium .s1) .e (.L (.R (.R (.L (.L (.L (.L .stop)))))))
  | .place .small .s2 => .toChild (.place .medium .s2) .fh (.L (.R (.R (.L (.L (.L (.R .stop)))))))
  | .place .small .s3 => .toChild (.place .medium .s3) .fd1 (.L (.R (.R (.L (.L (.L (.L .stop)))))))
  | .place .small .s5 => .toChild (.place .medium .s5) .r270 (.L (.R (.R (.L (.L (.R (.L .stop)))))))
  | .place .small .s6 => .toChild (.place .medium .s6) .r90 (.L (.R (.R (.L (.L (.L (.R .stop)))))))
  | .place .small .s7 => .toChild (.place .medium .s7) .fv (.L (.R (.R (.L (.L (.R (.L .stop)))))))
  | .place .small .s8 => .toChild (.place .medium .s8) .r180 (.L (.R (.R (.L (.L (.R (.R .stop)))))))
  | .slide .s4 .s1 => .toChild (.place .large .s4) .e (.L (.L (.R (.R (.L (.L .stop))))))
  | .slide .s4 .s2 => .toChild (.place .large .s4) .fh (.L (.L (.R (.R (.L (.R .stop))))))
  | .slide .s4 .s3 => .toChild (.place .large .s4) .fd1 (.L (.L (.R (.R (.L (.L .stop))))))
  | .slide .s4 .s5 => .toChild (.place .large .s4) .r270 (.L (.R (.R (.L (.R (.L (.L .stop)))))))
  | .slide .s4 .s6 => .toChild (.place .large .s4) .r90 (.L (.L (.R (.R (.L (.R .stop))))))
  | .slide .s4 .s7 => .toChild (.place .large .s4) .fv (.L (.R (.R (.L (.R (.L (.L .stop)))))))
  | .slide .s4 .s8 => .toChild (.place .large .s4) .r180 (.L (.R (.R (.L (.R (.L (.R .stop)))))))
  | _ => .toChild (.place .medium .s7) .e (.L (.R (.L (.R (.L (.L (.L .stop))))))))
private def w9_3 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .large .s4) .fh (.L (.L (.L (.R (.L (.R .stop))))))
  | .place .large .s3 => .toChild (.place .large .s4) .fd1 (.L (.R (.L (.L (.L (.L (.L .stop)))))))
  | .place .large .s4 => .toChild (.place .large .s2) .e (.L (.R (.L (.R (.R (.L (.R .stop)))))))
  | .place .large .s5 => .toChild (.place .large .s4) .fh (.L (.R (.L (.L (.L (.R (.L .stop)))))))
  | .place .large .s6 => .toChild (.place .large .s4) .r90 (.L (.L (.L (.R (.L (.R .stop))))))
  | .place .large .s7 => .toChild (.place .large .s4) .r90 (.L (.R (.L (.L (.L (.R (.L .stop)))))))
  | .place .large .s8 => .toChild (.place .large .s4) .r270 (.L (.L (.L (.R (.R (.R .stop))))))
  | .place .medium .s1 => .toChild (.place .large .s1) .e (.L (.R (.R (.L (.R (.R (.L .stop)))))))
  | .place .medium .s2 => .toChild (.place .large .s2) .e (.L (.R (.R (.L (.R (.R (.R .stop)))))))
  | .place .medium .s3 => .toChild (.place .large .s3) .fd1 (.L (.R (.R (.L (.R (.R (.L .stop)))))))
  | .place .medium .s4 => .toChild (.place .large .s4) .e (.L (.R (.R (.R (.L (.L (.L .stop)))))))
  | .place .medium .s5 => .toChild (.place .large .s4) .fh (.L (.R (.R (.R (.L (.L (.R .stop)))))))
  | .place .medium .s6 => .toChild (.place .large .s6) .r90 (.L (.R (.R (.L (.R (.R (.R .stop)))))))
  | .place .medium .s7 => .toChild (.place .large .s4) .r90 (.L (.R (.R (.R (.L (.L (.R .stop)))))))
  | .place .medium .s8 => .toChild (.place .large .s8) .r90 (.L (.R (.R (.R (.L (.R (.L .stop)))))))
  | .place .small .s1 => .toChild (.place .large .s1) .e (.L (.R (.R (.R (.L (.R (.R .stop)))))))
  | .place .small .s2 => .toChild (.place .large .s2) .e (.L (.R (.R (.R (.R (.L (.L .stop)))))))
  | .place .small .s3 => .toChild (.place .large .s3) .fd1 (.L (.R (.R (.R (.L (.R (.R .stop)))))))
  | .place .small .s4 => .toChild (.place .large .s4) .e (.L (.R (.R (.R (.R (.L (.R .stop)))))))
  | .place .small .s5 => .toChild (.place .large .s4) .fh (.L (.R (.R (.R (.R (.R (.L .stop)))))))
  | .place .small .s6 => .toChild (.place .large .s6) .fd1 (.L (.R (.R (.R (.R (.L (.L .stop)))))))
  | .place .small .s7 => .toChild (.place .large .s4) .r90 (.L (.R (.R (.R (.R (.R (.L .stop)))))))
  | .place .small .s8 => .toChild (.place .large .s8) .r90 (.L (.R (.R (.R (.R (.R (.R .stop)))))))
  | _ => .toChild (.place .large .s4) .e (.L (.R (.L (.L (.L (.L (.L .stop))))))))
private def w9_4 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .large .s4) .fh (.L (.L (.L (.R (.L (.L .stop))))))
  | .place .large .s3 => .toChild (.place .large .s4) .fd1 (.L (.R (.L (.L (.L (.L (.R .stop)))))))
  | .place .large .s4 => .toChild (.place .large .s0) .e (.L (.R (.L (.R (.R (.L (.L .stop)))))))
  | .place .large .s5 => .toChild (.place .large .s4) .r270 (.L (.R (.L (.L (.L (.L (.R .stop)))))))
  | .place .large .s6 => .toChild (.place .large .s4) .fd1 (.L (.L (.L (.R (.R (.L .stop))))))
  | .place .large .s7 => .toChild (.place .large .s4) .r90 (.L (.R (.L (.L (.L (.R (.R .stop)))))))
  | .place .large .s8 => .toChild (.place .large .s4) .r270 (.L (.L (.L (.R (.R (.L .stop))))))
  | .place .medium .s0 => .toChild (.place .large .s0) .e (.L (.R (.R (.L (.R (.R (.L .stop)))))))
  | .place .medium .s2 => .toChild (.place .large .s2) .fh (.L (.R (.R (.L (.R (.R (.L .stop)))))))
  | .place .medium .s3 => .toChild (.place .large .s4) .e (.R (.L (.L (.L (.L (.L .stop))))))
  | .place .medium .s4 => .toChild (.place .large .s4) .e (.R (.L (.L (.L (.L (.R .stop))))))
  | .place .medium .s5 => .toChild (.place .large .s4) .fh (.R (.L (.L (.L (.L (.L .stop))))))
  | .place .medium .s6 => .toChild (.place .large .s4) .fd1 (.R (.L (.L (.L (.R (.L .stop))))))
  | .place .medium .s7 => .toChild (.place .large .s7) .r90 (.R (.L (.L (.L (.R (.R .stop))))))
  | .place .medium .s8 => .toChild (.place .large .s4) .r270 (.R (.L (.L (.L (.R (.L .stop))))))
  | .place .small .s0 => .toChild (.place .large .s0) .e (.R (.L (.L (.R (.L (.L .stop))))))
  | .place .small .s2 => .toChild (.place .large .s2) .fh (.R (.L (.L (.R (.L (.L .stop))))))
  | .place .small .s3 => .toChild (.place .large .s4) .e (.R (.L (.L (.R (.L (.R .stop))))))
  | .place .small .s4 => .toChild (.place .large .s4) .e (.R (.L (.L (.R (.R (.L .stop))))))
  | .place .small .s5 => .toChild (.place .large .s4) .fh (.R (.L (.L (.R (.L (.R .stop))))))
  | .place .small .s6 => .toChild (.place .large .s4) .fd1 (.R (.L (.L (.R (.R (.R .stop))))))
  | .place .small .s7 => .toChild (.place .large .s7) .r270 (.R (.L (.R (.L (.L (.L .stop))))))
  | .place .small .s8 => .toChild (.place .large .s4) .r270 (.R (.L (.L (.R (.R (.R .stop))))))
  | _ => .toChild (.place .large .s4) .e (.L (.L (.L (.R (.L (.L .stop)))))))
private def w9_5 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .large .s0) .e (.R (.L (.R (.L (.R (.L .stop))))))
  | .place .large .s2 => .toChild (.place .large .s8) .r270 (.R (.L (.R (.L (.L (.R .stop))))))
  | .place .large .s3 => .toChild (.place .large .s6) .r90 (.R (.L (.R (.L (.R (.L .stop))))))
  | .place .large .s5 => .toChild (.place .large .s2) .r270 (.R (.L (.R (.L (.R (.L .stop))))))
  | .place .large .s6 => .toChild (.place .large .s0) .r90 (.R (.L (.R (.L (.L (.R .stop))))))
  | .place .large .s7 => .toChild (.place .large .s8) .r180 (.R (.L (.R (.L (.R (.L .stop))))))
  | .place .large .s8 => .toChild (.place .large .s6) .r180 (.R (.L (.R (.L (.L (.R .stop))))))
  | .place .medium .s0 => .toChild (.place .large .s0) .e (.L (.R (.R (.R (.L (.L (.L .stop)))))))
  | .place .medium .s1 => .toChild (.place .large .s1) .e (.R (.L (.L (.L (.L (.R .stop))))))
  | .place .medium .s2 => .toChild (.place .large .s2) .r270 (.L (.R (.R (.R (.L (.L (.L .stop)))))))
  | .place .medium .s3 => .toChild (.place .large .s3) .r90 (.R (.L (.L (.L (.L (.R .stop))))))
  | .place .medium .s5 => .toChild (.place .large .s5) .r270 (.R (.L (.L (.L (.L (.R .stop))))))
  | .place .medium .s6 => .toChild (.place .large .s6) .r90 (.L (.R (.R (.R (.L (.L (.L .stop)))))))
  | .place .medium .s7 => .toChild (.place .large .s7) .r180 (.R (.L (.L (.L (.L (.R .stop))))))
  | .place .medium .s8 => .toChild (.place .large .s8) .r180 (.L (.R (.R (.R (.L (.L (.L .stop)))))))
  | .place .small .s0 => .toChild (.place .large .s0) .e (.R (.L (.R (.L (.R (.R .stop))))))
  | .place .small .s1 => .toChild (.place .large .s1) .e (.R (.L (.R (.R (.L (.L .stop))))))
  | .place .small .s2 => .toChild (.place .large .s2) .r270 (.R (.L (.R (.L (.R (.R .stop))))))
  | .place .small .s3 => .toChild (.place .large .s3) .r90 (.R (.L (.R (.R (.L (.L .stop))))))
  | .place .small .s5 => .toChild (.place .large .s5) .r270 (.R (.L (.R (.R (.L (.L .stop))))))
  | .place .small .s6 => .toChild (.place .large .s6) .r90 (.R (.L (.R (.L (.R (.R .stop))))))
  | .place .small .s7 => .toChild (.place .large .s7) .r180 (.R (.L (.R (.R (.L (.L .stop))))))
  | .place .small .s8 => .toChild (.place .large .s8) .r180 (.R (.L (.R (.L (.R (.R .stop))))))
  | _ => .toChild (.place .large .s2) .e (.R (.L (.R (.L (.L (.R .stop)))))))
private def w9_6 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .large .s3) .fh (.R (.L (.R (.R (.L (.R .stop))))))
  | .place .large .s3 => .toChild (.place .large .s4) .fd1 (.L (.R (.L (.L (.R (.L (.L .stop)))))))
  | .place .large .s4 => .toChild (.place .medium .s8) .e (.R (.L (.R (.R (.R (.L .stop))))))
  | .place .large .s5 => .toChild (.place .large .s4) .fh (.L (.R (.L (.L (.R (.R (.L .stop)))))))
  | .place .large .s6 => .toChild (.place .large .s1) .r90 (.R (.L (.R (.R (.L (.R .stop))))))
  | .place .large .s7 => .toChild (.place .large .s4) .r90 (.L (.R (.L (.L (.R (.R (.L .stop)))))))
  | .place .large .s8 => .toChild (.place .large .s4) .r270 (.L (.L (.R (.L (.R (.R .stop))))))
  | .place .medium .s1 => .toChild (.place .large .s1) .e (.R (.L (.L (.R (.L (.L .stop))))))
  | .place .medium .s2 => .toChild (.place .large .s2) .fh (.L (.R (.R (.R (.R (.L (.L .stop)))))))
  | .place .medium .s3 => .toChild (.place .large .s3) .fd1 (.R (.L (.L (.R (.L (.L .stop))))))
  | .place .medium .s4 => .toChild (.place .large .s4) .e (.R (.L (.R (.L (.R (.R .stop))))))
  | .place .medium .s5 => .toChild (.place .large .s4) .fh (.R (.L (.R (.R (.R (.R .stop))))))
  | .place .medium .s6 => .toChild (.place .large .s6) .r90 (.L (.R (.R (.R (.R (.L (.L .stop)))))))
  | .place .medium .s7 => .toChild (.place .large .s4) .r90 (.R (.L (.R (.R (.R (.R .stop))))))
  | .place .medium .s8 => .toChild (.place .large .s8) .r270 (.L (.R (.R (.R (.R (.R (.R .stop)))))))
  | .place .small .s1 => .toChild (.place .large .s1) .e (.R (.R (.L (.L (.L (.L (.L .stop)))))))
  | .place .small .s2 => .toChild (.place .large .s2) .e (.R (.R (.L (.L (.L (.L (.R .stop)))))))
  | .place .small .s3 => .toChild (.place .large .s3) .fd1 (.R (.R (.L (.L (.L (.L (.L .stop)))))))
  | .place .small .s4 => .toChild (.place .large .s4) .e (.R (.R (.L (.L (.L (.R (.L .stop)))))))
  | .place .small .s5 => .toChild (.place .large .s4) .fh (.R (.R (.L (.L (.L (.R (.R .stop)))))))
  | .place .small .s6 => .toChild (.place .large .s6) .r90 (.R (.R (.L (.L (.L (.L (.R .stop)))))))
  | .place .small .s7 => .toChild (.place .large .s4) .r90 (.R (.R (.L (.L (.L (.R (.R .stop)))))))
  | .place .small .s8 => .toChild (.place .large .s8) .r90 (.R (.R (.L (.L (.R (.L (.L .stop)))))))
  | _ => .toChild (.place .large .s4) .e (.L (.R (.L (.L (.R (.L (.L .stop))))))))
private def w9_7 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .large .s4) .e (.R (.R (.L (.L (.R (.L (.R .stop)))))))
  | .place .large .s2 => .toChild (.place .large .s4) .fh (.L (.L (.R (.L (.L (.L .stop))))))
  | .place .large .s3 => .toChild (.place .large .s4) .fd1 (.R (.R (.L (.L (.R (.R (.L .stop)))))))
  | .place .large .s4 => .toChild (.place .large .s0) .e (.L (.R (.R (.L (.L (.L (.L .stop)))))))
  | .place .large .s5 => .toChild (.place .large .s4) .r270 (.R (.R (.L (.L (.R (.R (.L .stop)))))))
  | .place .large .s6 => .toChild (.place .large .s4) .fd1 (.R (.R (.L (.L (.R (.R (.R .stop)))))))
  | .place .large .s7 => .toChild (.place .large .s4) .r90 (.L (.R (.L (.L (.R (.R (.R .stop)))))))
  | .place .large .s8 => .toChild (.place .large .s4) .r270 (.R (.R (.L (.L (.R (.R (.R .stop)))))))
  | .place .medium .s0 => .toChild (.place .large .s0) .e (.R (.R (.L (.R (.L (.L (.L .stop)))))))
  | .place .medium .s2 => .toChild (.place .large .s2) .fh (.R (.R (.L (.R (.L (.L (.L .stop)))))))
  | .place .medium .s3 => .toChild (.place .large .s4) .fd1 (.R (.R (.L (.R (.L (.L (.R .stop)))))))
  | .place .medium .s4 => .toChild (.place .large .s4) .e (.R (.R (.L (.R (.L (.R (.L .stop)))))))
  | .place .medium .s5 => .toChild (.place .large .s4) .r270 (.R (.R (.L (.R (.L (.L (.R .stop)))))))
  | .place .medium .s6 => .toChild (.place .large .s4) .fd1 (.R (.R (.L (.R (.L (.R (.R .stop)))))))
  | .place .medium .s7 => .toChild (.place .large .s7) .r90 (.R (.R (.L (.R (.R (.L (.L .stop)))))))
  | .place .medium .s8 => .toChild (.place .large .s4) .r270 (.R (.R (.L (.R (.L (.R (.R .stop)))))))
  | .place .small .s0 => .toChild (.place .large .s0) .e (.R (.R (.L (.R (.R (.L (.R .stop)))))))
  | .place .small .s2 => .toChild (.place .large .s2) .fh (.R (.R (.L (.R (.R (.L (.R .stop)))))))
  | .place .small .s3 => .toChild (.place .large .s4) .e (.R (.R (.L (.R (.R (.R (.L .stop)))))))
  | .place .small .s4 => .toChild (.place .large .s4) .e (.R (.R (.L (.R (.R (.R (.R .stop)))))))
  | .place .small .s5 => .toChild (.place .large .s4) .fh (.R (.R (.L (.R (.R (.R (.L .stop)))))))
  | .place .small .s6 => .toChild (.place .large .s4) .fd1 (.R (.R (.R (.L (.L .stop)))))
  | .place .small .s7 => .toChild (.place .large .s7) .r90 (.R (.R (.R (.L (.R .stop)))))
  | .place .small .s8 => .toChild (.place .large .s4) .r270 (.R (.R (.R (.L (.L .stop)))))
  | _ => .toChild (.place .large .s4) .e (.L (.L (.R (.L (.L (.L .stop)))))))
private def w9_8 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .large .s0) .e (.R (.R (.R (.R (.R .stop)))))
  | .place .large .s2 => .toChild (.place .large .s8) .r270 (.R (.R (.R (.R (.L .stop)))))
  | .place .large .s3 => .toChild (.place .large .s6) .r90 (.R (.R (.R (.R (.R .stop)))))
  | .place .large .s5 => .toChild (.place .large .s2) .r270 (.R (.R (.R (.R (.R .stop)))))
  | .place .large .s6 => .toChild (.place .large .s0) .r90 (.R (.R (.R (.R (.L .stop)))))
  | .place .large .s7 => .toChild (.place .large .s8) .r180 (.R (.R (.R (.R (.R .stop)))))
  | .place .large .s8 => .toChild (.place .large .s6) .r180 (.R (.R (.R (.R (.L .stop)))))
  | .place .medium .s0 => .toChild (.place .large .s0) .e (.L (.R (.R (.R (.R (.L (.R .stop)))))))
  | .place .medium .s1 => .toChild (.place .large .s1) .e (.R (.L (.L (.R (.R (.L .stop))))))
  | .place .medium .s2 => .toChild (.place .large .s2) .r270 (.L (.R (.R (.R (.R (.L (.R .stop)))))))
  | .place .medium .s3 => .toChild (.place .large .s3) .r90 (.R (.L (.L (.R (.R (.L .stop))))))
  | .place .medium .s5 => .toChild (.place .large .s5) .r270 (.R (.L (.L (.R (.R (.L .stop))))))
  | .place .medium .s6 => .toChild (.place .large .s6) .r90 (.L (.R (.R (.R (.R (.L (.R .stop)))))))
  | .place .medium .s7 => .toChild (.place .large .s7) .r180 (.R (.L (.L (.R (.R (.L .stop))))))
  | .place .medium .s8 => .toChild (.place .large .s8) .r180 (.L (.R (.R (.R (.R (.L (.R .stop)))))))
  | .place .small .s0 => .toChild (.place .large .s0) .e (.R (.R (.L (.L (.L (.R (.L .stop)))))))
  | .place .small .s1 => .toChild (.place .medium .s1) .e (.R (.R (.L (.R (.R (.R (.R .stop)))))))
  | .place .small .s2 => .toChild (.place .large .s2) .r270 (.R (.R (.L (.L (.L (.R (.L .stop)))))))
  | .place .small .s3 => .toChild (.place .medium .s3) .r90 (.R (.R (.L (.R (.R (.R (.R .stop)))))))
  | .place .small .s5 => .toChild (.place .medium .s5) .r270 (.R (.R (.L (.R (.R (.R (.R .stop)))))))
  | .place .small .s6 => .toChild (.place .large .s6) .r90 (.R (.R (.L (.L (.L (.R (.L .stop)))))))
  | .place .small .s7 => .toChild (.place .medium .s7) .r180 (.R (.R (.L (.R (.R (.R (.R .stop)))))))
  | .place .small .s8 => .toChild (.place .large .s8) .r180 (.R (.R (.L (.L (.L (.R (.L .stop)))))))
  | _ => .toChild (.place .large .s2) .e (.R (.R (.R (.R (.L .stop))))))

private def tree9 : BinTree Board :=
  .node
  (.node
    (.node
      (.leaf { c0 := { l := .p1 }, c4 := { l := .p2 } })
      (.leaf { c1 := { l := .p1 }, c4 := { l := .p2 } }))
    (.node
      (.leaf { c0 := { l := .p2 }, c4 := { l := .p1 } })
      (.leaf { c0 := { m := .p1, l := .p2 } })))
  (.node
    (.node
      (.leaf { c1 := { m := .p1, l := .p2 } })
      (.leaf { c4 := { m := .p1, l := .p2 } }))
    (.node
      (.leaf { c0 := { s := .p1, l := .p2 } })
      (.node
        (.leaf { c1 := { s := .p1, m := .p2 } })
        (.leaf { c4 := { s := .p1, l := .p2 } }))))
private def witTree9 : BinTree (Move → DefWitness Move D4) :=
  (.node (.node (.node (.leaf w9_0) (.leaf w9_1)) (.node (.leaf w9_2) (.leaf w9_3))) (.node (.node (.leaf w9_4) (.leaf w9_5)) (.node (.leaf w9_6) (.node (.leaf w9_7) (.leaf w9_8)))))

private theorem tree9_ok : tree9.Forall (fun s => ¬ WinsIn gobbletGame 9 s) :=
  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer7.tree7 Layer7.tree7_ok tree9 witTree9 (by decide)

private def rootWitness : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .large .s4) .e (.L (.L (.R .stop)))
  | .place .large .s2 => .toChild (.place .large .s4) .r270 (.L (.L (.L .stop)))
  | .place .large .s3 => .toChild (.place .large .s4) .r90 (.L (.L (.R .stop)))
  | .place .large .s4 => .toChild (.place .large .s0) .e (.L (.R (.L .stop)))
  | .place .large .s5 => .toChild (.place .large .s4) .r270 (.L (.L (.R .stop)))
  | .place .large .s6 => .toChild (.place .large .s4) .r90 (.L (.L (.L .stop)))
  | .place .large .s7 => .toChild (.place .large .s4) .r180 (.L (.L (.R .stop)))
  | .place .large .s8 => .toChild (.place .large .s4) .r180 (.L (.L (.L .stop)))
  | .place .medium .s0 => .toChild (.place .large .s0) .e (.L (.R (.R .stop)))
  | .place .medium .s1 => .toChild (.place .large .s1) .e (.R (.L (.L .stop)))
  | .place .medium .s2 => .toChild (.place .large .s2) .r270 (.L (.R (.R .stop)))
  | .place .medium .s3 => .toChild (.place .large .s3) .r90 (.R (.L (.L .stop)))
  | .place .medium .s4 => .toChild (.place .large .s4) .e (.R (.L (.R .stop)))
  | .place .medium .s5 => .toChild (.place .large .s5) .r270 (.R (.L (.L .stop)))
  | .place .medium .s6 => .toChild (.place .large .s6) .r90 (.L (.R (.R .stop)))
  | .place .medium .s7 => .toChild (.place .large .s7) .r180 (.R (.L (.L .stop)))
  | .place .medium .s8 => .toChild (.place .large .s8) .r180 (.L (.R (.R .stop)))
  | .place .small .s0 => .toChild (.place .large .s0) .e (.R (.R (.L .stop)))
  | .place .small .s1 => .toChild (.place .medium .s1) .e (.R (.R (.R (.L .stop))))
  | .place .small .s2 => .toChild (.place .large .s2) .r270 (.R (.R (.L .stop)))
  | .place .small .s3 => .toChild (.place .medium .s3) .r90 (.R (.R (.R (.L .stop))))
  | .place .small .s4 => .toChild (.place .large .s4) .e (.R (.R (.R (.R .stop))))
  | .place .small .s5 => .toChild (.place .medium .s5) .r270 (.R (.R (.R (.L .stop))))
  | .place .small .s6 => .toChild (.place .large .s6) .r90 (.R (.R (.L .stop)))
  | .place .small .s7 => .toChild (.place .medium .s7) .r180 (.R (.R (.R (.L .stop))))
  | .place .small .s8 => .toChild (.place .large .s8) .r180 (.R (.R (.L .stop)))
  | _ => .toChild (.place .large .s4) .e (.L (.L (.L .stop))))

end Games.GobbletGobblers.LowerBound

namespace Games.GobbletGobblers

open GameTheory

/-- **Lower Bound Theorem**: Player 1 cannot force a win in 11 (or fewer) plies
from the empty 3×3 board in Gobblet Gobblers. -/
theorem no_win_in_11 : ¬ WinsIn gobbletGame 11 initialBoard :=
  not_winsIn_of_checkDefNode gobbletD4Symmetry initialBoard
    LowerBound.tree9 LowerBound.tree9_ok LowerBound.rootWitness (by decide)

/-- **Exact Optimal Game Length Theorem**: 13 plies is the exact minimum forced-win
depth for Player 1 in Gobblet Gobblers (win in 13, impossible in 11). -/
theorem optimal_win_ply :
    WinsIn gobbletGame 13 initialBoard ∧ ¬ WinsIn gobbletGame 11 initialBoard :=
  ⟨first_player_wins, no_win_in_11⟩

end Games.GobbletGobblers
