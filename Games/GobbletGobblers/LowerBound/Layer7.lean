/-
# Gobblet Gobblers Lower Bound — Layer7 (Depth 7)

Verifies `¬ WinsIn gobbletGame 7 s` for 84 canonical positions.
-/

import Games.GobbletGobblers.LowerBound.Layer5

namespace Games.GobbletGobblers.LowerBound.Layer7

open GameTheory

private def w0 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s2 => .toChild (.place .medium .s0) .fh (.L (.L (.L (.L (.L (.L (.L (.L .stop))))))))
  | .slide .s0 .s6 => .toChild (.place .large .s0) .fd1 (.L (.L (.L (.L (.L (.L (.L (.R .stop))))))))
  | .slide .s1 .s2 => .toChild (.place .large .s1) .fh (.L (.L (.L (.L (.L (.L (.R (.L .stop))))))))
  | .slide .s1 .s6 => .toChild (.place .large .s3) .fd1 (.L (.L (.L (.L (.L (.L (.R (.R .stop))))))))
  | _ => .oppWin (.place .large .s6))
private def w1 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s7 => .toChild (.place .medium .s3) .fd1 (.L (.L (.L (.L (.L (.R (.L (.L .stop))))))))
  | .slide .s0 .s7 => .toChild (.place .medium .s0) .fd2 (.L (.L (.L (.L (.L (.R (.L (.R .stop))))))))
  | .slide .s2 .s7 => .toChild (.place .medium .s2) .r90 (.L (.L (.L (.L (.L (.R (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s7))
private def w2 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s8 => .toChild (.slide .s0 .s8) .fh (.L (.L (.L (.L (.L (.R (.R (.L .stop))))))))
  | .slide .s2 .s8 => .toChild (.place .medium .s6) .fv (.L (.L (.L (.L (.L (.R (.R (.R .stop))))))))
  | .slide .s3 .s8 => .toChild (.place .medium .s5) .r270 (.L (.L (.L (.L (.R (.L (.L (.L .stop))))))))
  | _ => .oppWin (.place .medium .s8))
private def w3 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s2 .s0 => .toChild (.place .large .s3) .fd1 (.L (.L (.L (.L (.L (.L (.R (.L .stop))))))))
  | .slide .s2 .s8 => .toChild (.place .large .s7) .fv (.L (.L (.L (.L (.L (.L (.R (.R .stop))))))))
  | .slide .s6 .s0 => .toChild (.place .large .s1) .e (.L (.L (.L (.L (.L (.L (.R (.L .stop))))))))
  | .slide .s6 .s8 => .toChild (.place .large .s5) .r270 (.L (.L (.L (.L (.L (.L (.R (.R .stop))))))))
  | _ => .oppWin (.place .large .s8))
private def w4 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s7 => .toChild (.place .medium .s2) .r90 (.L (.L (.L (.L (.R (.L (.L (.R .stop))))))))
  | .place .medium .s7 => .toChild (.slide .s4 .s7) .fd1 (.L (.L (.L (.L (.R (.L (.R (.L .stop))))))))
  | .slide .s0 .s7 => .toChild (.place .medium .s0) .r90 (.L (.L (.L (.L (.R (.L (.R (.R .stop))))))))
  | _ => .oppWin (.place .medium .s7))
private def w5 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s6 => .toChild (.place .medium .s3) .fd1 (.L (.L (.L (.L (.R (.R (.L (.L .stop))))))))
  | .place .medium .s6 => .toChild (.slide .s4 .s6) .e (.L (.L (.L (.L (.R (.R (.L (.R .stop))))))))
  | .slide .s0 .s6 => .toChild (.place .medium .s8) .r180 (.L (.L (.L (.L (.R (.R (.R (.L .stop))))))))
  | _ => .oppWin (.place .medium .s6))
private def w6 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s5 => .toChild (.place .medium .s8) .fh (.L (.L (.L (.L (.R (.R (.R (.R .stop))))))))
  | .place .medium .s5 => .toChild (.slide .s4 .s5) .fh (.L (.L (.L (.L (.R (.L (.R (.L .stop))))))))
  | .slide .s2 .s5 => .toChild (.place .medium .s6) .r180 (.L (.L (.L (.L (.R (.L (.R (.R .stop))))))))
  | _ => .oppWin (.place .medium .s5))
private def w7 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .medium .s1) .e (.L (.L (.L (.L (.R (.R (.L (.L .stop))))))))
  | .place .large .s1 => .toChild (.place .medium .s0) .e (.L (.L (.L (.R (.L (.L (.L (.L .stop))))))))
  | .place .large .s3 => .toChild (.place .medium .s0) .e (.L (.L (.L (.R (.L (.L (.L (.R .stop))))))))
  | .place .large .s5 => .toChild (.place .medium .s8) .fd2 (.L (.L (.L (.R (.L (.L (.L (.L .stop))))))))
  | .place .large .s7 => .toChild (.place .medium .s8) .fd2 (.L (.L (.L (.R (.L (.L (.L (.R .stop))))))))
  | .place .large .s8 => .toChild (.place .medium .s5) .fd2 (.L (.L (.L (.L (.R (.R (.L (.L .stop))))))))
  | .place .medium .s0 => .toChild (.slide .s4 .s0) .e (.L (.L (.L (.R (.L (.L (.R (.L .stop))))))))
  | .place .medium .s1 => .toChild (.slide .s6 .s1) .e (.L (.L (.L (.R (.L (.L (.R (.R .stop))))))))
  | .place .medium .s3 => .toChild (.place .medium .s0) .e (.L (.L (.L (.R (.L (.R (.L (.L .stop))))))))
  | .place .medium .s5 => .toChild (.slide .s6 .s5) .fd2 (.L (.L (.L (.R (.L (.L (.R (.R .stop))))))))
  | .place .medium .s7 => .toChild (.place .medium .s8) .fd2 (.L (.L (.L (.R (.L (.R (.L (.L .stop))))))))
  | .place .medium .s8 => .toChild (.slide .s4 .s8) .fd2 (.L (.L (.L (.R (.L (.L (.R (.L .stop))))))))
  | .place .small .s0 => .toChild (.place .medium .s0) .e (.L (.L (.L (.R (.L (.R (.L (.R .stop))))))))
  | .place .small .s1 => .toChild (.place .medium .s1) .e (.L (.L (.L (.R (.L (.R (.R (.L .stop))))))))
  | .place .small .s3 => .toChild (.place .medium .s3) .e (.L (.L (.L (.R (.L (.R (.R (.R .stop))))))))
  | .place .small .s5 => .toChild (.place .medium .s5) .fd2 (.L (.L (.L (.R (.L (.R (.R (.L .stop))))))))
  | .place .small .s7 => .toChild (.place .medium .s7) .fd2 (.L (.L (.L (.R (.L (.R (.R (.R .stop))))))))
  | .place .small .s8 => .toChild (.place .medium .s8) .fd2 (.L (.L (.L (.R (.L (.R (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s2))
private def w8 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .medium .s2) .e (.L (.L (.L (.R (.R (.L (.L (.L .stop))))))))
  | .place .large .s7 => .toChild (.place .large .s2) .r90 (.L (.L (.L (.R (.R (.L (.L (.R .stop))))))))
  | .slide .s0 .s1 => .toChild (.place .large .s0) .e (.L (.L (.L (.R (.R (.L (.R (.L .stop))))))))
  | .slide .s0 .s7 => .toChild (.place .large .s0) .r90 (.L (.L (.L (.R (.R (.L (.R (.R .stop))))))))
  | _ => .oppWin (.place .large .s7))
private def w9 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .large .s1) .fh (.L (.L (.L (.R (.R (.R (.L (.L .stop))))))))
  | .place .large .s6 => .toChild (.place .large .s3) .fd1 (.L (.L (.L (.R (.R (.R (.L (.R .stop))))))))
  | .slide .s0 .s2 => .toChild (.place .large .s8) .r270 (.L (.L (.L (.R (.R (.R (.R (.L .stop))))))))
  | .slide .s0 .s6 => .toChild (.place .large .s8) .r180 (.L (.L (.L (.R (.R (.R (.R (.R .stop))))))))
  | _ => .oppWin (.place .large .s6))
private def w10 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s5 => .toChild (.place .medium .s8) .fh (.L (.L (.R (.L (.L (.L (.L (.L .stop))))))))
  | .place .medium .s5 => .toChild (.slide .s3 .s5) .fh (.L (.L (.R (.L (.L (.L (.L (.R .stop))))))))
  | .slide .s2 .s5 => .toChild (.place .medium .s6) .r180 (.L (.L (.R (.L (.L (.L (.R (.L .stop))))))))
  | _ => .oppWin (.place .medium .s5))
private def w11 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .medium .s1) .e (.L (.L (.R (.L (.L (.L (.R (.R .stop))))))))
  | .place .large .s1 => .toChild (.place .medium .s0) .e (.L (.L (.R (.L (.L (.R (.L (.L .stop))))))))
  | .place .large .s3 => .toChild (.place .medium .s0) .e (.L (.L (.R (.L (.L (.R (.L (.R .stop))))))))
  | .place .large .s5 => .toChild (.place .medium .s8) .fd2 (.L (.L (.R (.L (.L (.R (.L (.L .stop))))))))
  | .place .large .s7 => .toChild (.place .medium .s8) .fd2 (.L (.L (.R (.L (.L (.R (.L (.R .stop))))))))
  | .place .large .s8 => .toChild (.place .medium .s5) .fd2 (.L (.L (.R (.L (.L (.L (.R (.R .stop))))))))
  | .place .medium .s0 => .toChild (.slide .s4 .s0) .e (.L (.L (.R (.L (.L (.R (.R (.L .stop))))))))
  | .place .medium .s1 => .toChild (.slide .s4 .s0) .e (.L (.L (.R (.L (.L (.R (.R (.R .stop))))))))
  | .place .medium .s3 => .toChild (.place .medium .s0) .e (.L (.L (.R (.L (.R (.L (.L (.L .stop))))))))
  | .place .medium .s5 => .toChild (.slide .s4 .s8) .fd2 (.L (.L (.R (.L (.L (.R (.R (.R .stop))))))))
  | .place .medium .s7 => .toChild (.place .medium .s8) .fd2 (.L (.L (.R (.L (.R (.L (.L (.L .stop))))))))
  | .place .medium .s8 => .toChild (.slide .s4 .s8) .fd2 (.L (.L (.R (.L (.L (.R (.R (.L .stop))))))))
  | .place .small .s0 => .toChild (.place .medium .s0) .e (.L (.L (.R (.L (.R (.L (.L (.R .stop))))))))
  | .place .small .s1 => .toChild (.place .medium .s1) .e (.L (.L (.R (.L (.R (.L (.R (.L .stop))))))))
  | .place .small .s3 => .toChild (.place .medium .s3) .e (.L (.L (.R (.L (.R (.L (.R (.R .stop))))))))
  | .place .small .s5 => .toChild (.place .medium .s5) .fd2 (.L (.L (.R (.L (.R (.L (.R (.L .stop))))))))
  | .place .small .s7 => .toChild (.place .medium .s7) .fd2 (.L (.L (.R (.L (.R (.L (.R (.R .stop))))))))
  | .place .small .s8 => .toChild (.place .medium .s8) .fd2 (.L (.L (.R (.L (.R (.L (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s2))
private def w12 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s8 => .toChild (.place .medium .s2) .r270 (.L (.L (.L (.L (.L (.R (.R (.R .stop))))))))
  | .place .medium .s8 => .toChild (.place .medium .s6) .r270 (.L (.L (.R (.L (.R (.R (.L (.L .stop))))))))
  | .slide .s1 .s8 => .toChild (.place .medium .s2) .fd2 (.L (.L (.R (.L (.R (.R (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s8))
private def w13 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s6 => .toChild (.place .medium .s3) .fd1 (.L (.L (.L (.L (.R (.L (.L (.L .stop))))))))
  | .place .medium .s6 => .toChild (.slide .s2 .s6) .fd1 (.L (.L (.R (.L (.R (.R (.R (.L .stop))))))))
  | .slide .s0 .s6 => .toChild (.place .medium .s8) .fv (.L (.L (.R (.L (.R (.R (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s6))
private def w14 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s8 => .toChild (.slide .s0 .s8) .r90 (.L (.L (.R (.L (.R (.R (.R (.R .stop))))))))
  | .slide .s1 .s8 => .toChild (.place .medium .s6) .fv (.L (.L (.L (.L (.L (.R (.R (.R .stop))))))))
  | .slide .s3 .s8 => .toChild (.place .medium .s2) .r270 (.L (.L (.L (.L (.L (.R (.R (.R .stop))))))))
  | _ => .oppWin (.place .medium .s8))
private def w15 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s7 => .toChild (.place .medium .s0) .fv (.L (.L (.R (.R (.L (.L (.L (.L .stop))))))))
  | .slide .s3 .s7 => .toChild (.place .medium .s2) .fd2 (.L (.L (.R (.R (.L (.L (.L (.R .stop))))))))
  | .slide .s5 .s7 => .toChild (.place .medium .s0) .r90 (.L (.L (.R (.R (.L (.L (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s7))
private def s0 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.leaf { c0 := { l := .p1 }, c1 := { l := .p1 }, c2 := { m := .p2 }, c4 := { l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c1 := { l := .p2 }, c2 := { l := .p1 }, c4 := { l := .p2 } }))
      (.node
        (.leaf { c0 := { l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 } })
        (.leaf { c0 := { m := .p2 }, c2 := { l := .p1 }, c4 := { l := .p2 }, c6 := { l := .p1 } })))
    (.node
      (.node
        (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p2 } }))
      (.node
        (.leaf { c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 } })
        (.leaf { c2 := { l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p1, l := .p2 } }))))
  (.node
    (.node
      (.node
        (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2 }, c4 := { l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c2 := { s := .p1, m := .p2 }, c4 := { l := .p2 } }))
      (.node
        (.leaf { c2 := { l := .p1 }, c3 := { s := .p1, l := .p2 }, c4 := { l := .p2 } })
        (.leaf { c2 := { l := .p1 }, c4 := { l := .p2 }, c6 := { s := .p1, l := .p2 } })))
    (.node
      (.node
        (.leaf { c0 := { l := .p2 }, c1 := { l := .p1 }, c4 := { l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p2 } }))
      (.node
        (.leaf { c0 := { l := .p2 }, c1 := { l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 } })
        (.leaf { c1 := { l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { l := .p1 } }))))
private def wt0 : BinTree (Move → DefWitness Move D4) :=
  (.node (.node (.node (.node (.leaf w0) (.leaf w1)) (.node (.leaf w2) (.leaf w3))) (.node (.node (.leaf w4) (.leaf w5)) (.node (.leaf w6) (.leaf w7)))) (.node (.node (.node (.leaf w8) (.leaf w9)) (.node (.leaf w10) (.leaf w11))) (.node (.node (.leaf w12) (.leaf w13)) (.node (.leaf w14) (.leaf w15)))))
private theorem s0_ok : s0.Forall (fun s => ¬ WinsIn gobbletGame 7 s) :=
  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer5.tree5 Layer5.tree5_ok s0 wt0 (by decide)

private def w16 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s8 => .toChild (.place .medium .s2) .r270 (.L (.L (.L (.R (.L (.L (.L (.R .stop))))))))
  | .place .medium .s8 => .toChild (.place .medium .s2) .fh (.L (.L (.R (.R (.L (.L (.R (.L .stop))))))))
  | .slide .s1 .s8 => .toChild (.place .medium .s2) .r270 (.L (.L (.L (.L (.R (.R (.R (.L .stop))))))))
  | _ => .oppWin (.place .medium .s8))
private def w17 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s5 => .toChild (.place .medium .s0) .fh (.L (.L (.R (.R (.L (.L (.R (.R .stop))))))))
  | .place .medium .s5 => .toChild (.place .medium .s6) .e (.L (.L (.R (.R (.L (.R (.L (.L .stop))))))))
  | .slide .s1 .s5 => .toChild (.place .medium .s6) .r180 (.L (.L (.L (.L (.R (.L (.R (.R .stop))))))))
  | _ => .oppWin (.place .medium .s5))
private def w18 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s6 => .toChild (.place .medium .s0) .fd1 (.L (.L (.L (.R (.L (.L (.L (.L .stop))))))))
  | .place .medium .s6 => .toChild (.slide .s4 .s6) .fd1 (.L (.L (.R (.R (.L (.R (.L (.R .stop))))))))
  | .slide .s3 .s6 => .toChild (.place .medium .s8) .r180 (.L (.L (.L (.L (.R (.R (.R (.L .stop))))))))
  | _ => .oppWin (.place .medium .s6))
private def w19 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .medium .s6) .e (.L (.L (.L (.L (.R (.R (.R (.R .stop))))))))
  | .place .large .s1 => .toChild (.place .medium .s2) .e (.L (.L (.R (.R (.L (.L (.R (.R .stop))))))))
  | .place .large .s2 => .toChild (.place .medium .s8) .e (.L (.L (.L (.L (.R (.L (.L (.R .stop))))))))
  | .place .large .s6 => .toChild (.place .medium .s0) .fv (.L (.L (.L (.L (.R (.R (.R (.R .stop))))))))
  | .place .large .s7 => .toChild (.place .medium .s8) .fv (.L (.L (.R (.R (.L (.L (.R (.R .stop))))))))
  | .place .large .s8 => .toChild (.place .medium .s2) .fv (.L (.L (.L (.L (.R (.L (.L (.R .stop))))))))
  | .place .medium .s0 => .toChild (.slide .s5 .s0) .e (.L (.L (.R (.R (.L (.R (.R (.L .stop))))))))
  | .place .medium .s1 => .toChild (.place .medium .s2) .e (.L (.L (.R (.R (.L (.R (.R (.R .stop))))))))
  | .place .medium .s2 => .toChild (.place .medium .s8) .e (.L (.L (.R (.R (.R (.L (.L (.L .stop))))))))
  | .place .medium .s6 => .toChild (.slide .s5 .s6) .fv (.L (.L (.R (.R (.L (.R (.R (.L .stop))))))))
  | .place .medium .s7 => .toChild (.place .medium .s8) .fv (.L (.L (.R (.R (.L (.R (.R (.R .stop))))))))
  | .place .medium .s8 => .toChild (.place .medium .s2) .fv (.L (.L (.R (.R (.R (.L (.L (.L .stop))))))))
  | .place .small .s0 => .toChild (.place .medium .s0) .e (.L (.L (.R (.R (.R (.L (.L (.R .stop))))))))
  | .place .small .s1 => .toChild (.place .medium .s2) .e (.L (.L (.R (.R (.R (.L (.R (.L .stop))))))))
  | .place .small .s2 => .toChild (.place .medium .s2) .e (.L (.L (.R (.R (.R (.L (.R (.R .stop))))))))
  | .place .small .s6 => .toChild (.place .medium .s6) .fv (.L (.L (.R (.R (.R (.L (.L (.R .stop))))))))
  | .place .small .s7 => .toChild (.place .medium .s8) .fv (.L (.L (.R (.R (.R (.L (.R (.L .stop))))))))
  | .place .small .s8 => .toChild (.place .medium .s8) .fv (.L (.L (.R (.R (.R (.L (.R (.R .stop))))))))
  | _ => .oppWin (.place .medium .s3))
private def w20 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s8 => .toChild (.place .medium .s2) .r270 (.L (.L (.R (.L (.L (.R (.L (.R .stop))))))))
  | .place .medium .s8 => .toChild (.place .medium .s3) .r270 (.L (.L (.R (.R (.R (.R (.L (.L .stop))))))))
  | .slide .s1 .s8 => .toChild (.place .medium .s2) .r270 (.L (.L (.R (.R (.R (.R (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s8))
private def w21 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s5 => .toChild (.place .medium .s0) .fh (.L (.L (.R (.R (.R (.R (.R (.L .stop))))))))
  | .place .medium .s5 => .toChild (.place .medium .s6) .fh (.L (.L (.R (.R (.R (.R (.R (.R .stop))))))))
  | .slide .s1 .s5 => .toChild (.place .medium .s6) .r180 (.L (.L (.R (.L (.L (.L (.R (.L .stop))))))))
  | _ => .oppWin (.place .medium .s5))
private def w22 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s6 => .toChild (.place .medium .s0) .fd1 (.L (.L (.R (.L (.L (.R (.L (.L .stop))))))))
  | .place .medium .s6 => .toChild (.slide .s2 .s6) .fd1 (.L (.R (.L (.L (.L (.L (.L (.L .stop))))))))
  | .slide .s3 .s6 => .toChild (.place .medium .s8) .r180 (.L (.L (.R (.R (.R (.R (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s6))
private def w23 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .large .s6) .e (.L (.R (.L (.L (.L (.L (.L (.R .stop))))))))
  | .place .large .s1 => .toChild (.place .large .s2) .e (.L (.R (.L (.L (.L (.L (.R (.L .stop))))))))
  | .place .large .s2 => .toChild (.place .large .s8) .e (.L (.L (.L (.R (.R (.L (.L (.R .stop))))))))
  | .place .large .s5 => .toChild (.place .large .s1) .fh (.L (.R (.L (.L (.L (.L (.R (.R .stop))))))))
  | .place .large .s6 => .toChild (.place .large .s0) .fv (.L (.R (.L (.L (.L (.L (.L (.R .stop))))))))
  | .place .large .s7 => .toChild (.place .large .s8) .fv (.L (.R (.L (.L (.L (.L (.R (.L .stop))))))))
  | .place .large .s8 => .toChild (.place .large .s2) .fv (.L (.L (.L (.R (.R (.L (.L (.R .stop))))))))
  | .place .medium .s0 => .toChild (.place .large .s0) .e (.L (.R (.L (.L (.L (.R (.L (.L .stop))))))))
  | .place .medium .s1 => .toChild (.place .large .s2) .e (.L (.R (.L (.L (.L (.R (.L (.R .stop))))))))
  | .place .medium .s2 => .toChild (.place .large .s2) .e (.L (.R (.L (.L (.L (.R (.R (.L .stop))))))))
  | .place .medium .s6 => .toChild (.place .large .s6) .fv (.L (.R (.L (.L (.L (.R (.L (.L .stop))))))))
  | .place .medium .s7 => .toChild (.place .large .s8) .fv (.L (.R (.L (.L (.L (.R (.L (.R .stop))))))))
  | .place .medium .s8 => .toChild (.place .large .s8) .fv (.L (.R (.L (.L (.L (.R (.R (.L .stop))))))))
  | .place .small .s0 => .toChild (.place .large .s0) .e (.L (.R (.L (.L (.L (.R (.R (.R .stop))))))))
  | .place .small .s1 => .toChild (.place .large .s2) .e (.L (.R (.L (.L (.R (.L (.L (.L .stop))))))))
  | .place .small .s2 => .toChild (.place .large .s2) .e (.L (.R (.L (.L (.R (.L (.L (.R .stop))))))))
  | .place .small .s6 => .toChild (.place .large .s6) .fv (.L (.R (.L (.L (.L (.R (.R (.R .stop))))))))
  | .place .small .s7 => .toChild (.place .large .s8) .fv (.L (.R (.L (.L (.R (.L (.L (.L .stop))))))))
  | .place .small .s8 => .toChild (.place .large .s8) .fv (.L (.R (.L (.L (.R (.L (.L (.R .stop))))))))
  | .slide .s3 .s5 => .toChild (.place .large .s2) .r270 (.L (.L (.L (.R (.R (.L (.R (.L .stop))))))))
  | _ => .oppWin (.place .large .s3))
private def w24 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s3 => .toChild (.place .large .s3) .e (.L (.R (.L (.L (.R (.L (.R (.R .stop))))))))
  | .place .medium .s5 => .toChild (.place .large .s5) .fh (.L (.R (.L (.L (.R (.R (.L (.L .stop))))))))
  | .place .medium .s6 => .toChild (.place .large .s6) .fd1 (.L (.R (.L (.L (.R (.R (.L (.R .stop))))))))
  | .place .medium .s8 => .toChild (.place .large .s8) .r270 (.L (.R (.L (.L (.R (.R (.R (.L .stop))))))))
  | .place .small .s2 => .toChild (.place .medium .s2) .fh (.L (.R (.L (.L (.R (.R (.R (.R .stop))))))))
  | .place .small .s3 => .toChild (.place .large .s3) .e (.L (.R (.L (.R (.L (.L (.L (.L .stop))))))))
  | .place .small .s5 => .toChild (.place .medium .s5) .fh (.L (.R (.L (.R (.L (.L (.L (.R .stop))))))))
  | .place .small .s6 => .toChild (.place .large .s6) .fd1 (.L (.R (.L (.R (.L (.L (.R (.L .stop))))))))
  | .place .small .s8 => .toChild (.place .large .s8) .r270 (.L (.R (.L (.R (.L (.L (.R (.R .stop))))))))
  | .slide .s1 .s2 => .toChild (.place .large .s6) .r270 (.L (.R (.L (.R (.L (.R (.L (.L .stop))))))))
  | .slide .s1 .s3 => .toChild (.place .medium .s5) .r90 (.L (.R (.L (.R (.L (.R (.L (.R .stop))))))))
  | .slide .s1 .s5 => .toChild (.place .large .s3) .r270 (.L (.R (.L (.R (.L (.R (.R (.L .stop))))))))
  | .slide .s1 .s6 => .toChild (.place .medium .s2) .r90 (.L (.R (.L (.R (.L (.R (.R (.R .stop))))))))
  | .slide .s1 .s7 => .toChild (.place .medium .s1) .fv (.L (.R (.L (.R (.R (.L (.L (.L .stop))))))))
  | .slide .s1 .s8 => .toChild (.place .medium .s6) .r180 (.L (.R (.L (.R (.R (.L (.L (.R .stop))))))))
  | .slide .s4 .s2 => .toChild (.place .large .s4) .fh (.L (.R (.L (.R (.R (.L (.R (.L .stop))))))))
  | .slide .s4 .s3 => .toChild (.place .large .s4) .fd1 (.L (.R (.L (.R (.R (.L (.R (.R .stop))))))))
  | .slide .s4 .s5 => .toChild (.place .large .s4) .r270 (.L (.R (.L (.R (.R (.R (.L (.L .stop))))))))
  | .slide .s4 .s6 => .toChild (.place .large .s4) .fd1 (.L (.R (.L (.R (.R (.R (.L (.R .stop))))))))
  | .slide .s4 .s7 => .toChild (.place .medium .s4) .r90 (.L (.R (.L (.R (.R (.R (.R (.L .stop))))))))
  | .slide .s4 .s8 => .toChild (.place .large .s4) .r270 (.L (.R (.L (.R (.R (.R (.R (.R .stop))))))))
  | _ => .toChild (.place .large .s2) .fh (.L (.R (.L (.L (.R (.L (.R (.L .stop)))))))))
private def w25 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s5 => .toChild (.place .medium .s3) .r270 (.L (.R (.R (.L (.L (.L (.L (.L .stop))))))))
  | .slide .s0 .s8 => .toChild (.place .medium .s0) .fd2 (.L (.R (.R (.L (.L (.L (.L (.R .stop))))))))
  | .slide .s4 .s5 => .toChild (.place .large .s4) .fh (.L (.L (.L (.L (.L (.L (.L (.R .stop))))))))
  | .slide .s4 .s8 => .toChild (.place .medium .s4) .r270 (.L (.R (.R (.L (.L (.L (.R (.L .stop))))))))
  | _ => .oppWin (.place .large .s5))
private def w26 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s1 .s7 => .toChild (.place .medium .s1) .fv (.L (.R (.R (.L (.L (.L (.R (.R .stop))))))))
  | .slide .s1 .s8 => .toChild (.place .medium .s0) .r180 (.L (.R (.R (.L (.L (.R (.L (.L .stop))))))))
  | .slide .s4 .s7 => .toChild (.place .medium .s4) .r90 (.L (.R (.R (.L (.L (.R (.L (.R .stop))))))))
  | .slide .s4 .s8 => .toChild (.place .large .s4) .r270 (.L (.R (.R (.L (.L (.R (.R (.L .stop))))))))
  | _ => .oppWin (.place .large .s8))
private def w27 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s2 => .toChild (.place .medium .s6) .r270 (.L (.R (.R (.L (.L (.L (.L (.R .stop))))))))
  | .slide .s0 .s5 => .toChild (.place .medium .s3) .fd2 (.L (.R (.R (.L (.L (.L (.L (.L .stop))))))))
  | .slide .s4 .s2 => .toChild (.place .medium .s1) .fh (.L (.R (.R (.L (.L (.R (.R (.R .stop))))))))
  | .slide .s4 .s5 => .toChild (.place .large .s4) .fh (.L (.L (.L (.L (.L (.R (.R (.R .stop))))))))
  | _ => .oppWin (.place .large .s5))
private def w28 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .medium .s6) .fh (.L (.R (.R (.L (.R (.L (.L (.L .stop))))))))
  | .place .medium .s2 => .toChild (.slide .s0 .s2) .fh (.L (.R (.R (.L (.R (.L (.L (.R .stop))))))))
  | .slide .s4 .s2 => .toChild (.place .medium .s4) .fh (.L (.R (.R (.L (.R (.L (.R (.L .stop))))))))
  | _ => .oppWin (.place .medium .s2))
private def w29 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .medium .s7) .e (.L (.R (.L (.L (.R (.L (.R (.L .stop))))))))
  | .place .medium .s1 => .toChild (.slide .s2 .s1) .e (.L (.R (.R (.L (.R (.L (.L (.R .stop))))))))
  | .slide .s4 .s1 => .toChild (.place .medium .s4) .e (.L (.R (.R (.L (.R (.L (.R (.R .stop))))))))
  | _ => .oppWin (.place .medium .s1))
private def w30 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .medium .s0) .fh (.L (.R (.R (.L (.R (.R (.L (.R .stop))))))))
  | .place .large .s3 => .toChild (.place .medium .s5) .fd1 (.L (.R (.L (.L (.R (.R (.L (.L .stop))))))))
  | .place .large .s5 => .toChild (.place .medium .s3) .r270 (.L (.R (.R (.L (.R (.R (.R (.L .stop))))))))
  | .place .large .s7 => .toChild (.place .medium .s0) .r90 (.L (.R (.R (.L (.R (.R (.R (.R .stop))))))))
  | .place .large .s8 => .toChild (.place .medium .s0) .r270 (.L (.R (.R (.R (.L (.L (.L (.L (.L .stop)))))))))
  | .place .medium .s0 => .toChild (.slide .s6 .s0) .e (.L (.R (.R (.L (.R (.L (.L (.R .stop))))))))
  | .place .medium .s2 => .toChild (.slide .s6 .s2) .fh (.L (.R (.R (.L (.R (.L (.L (.R .stop))))))))
  | .place .medium .s3 => .toChild (.slide .s6 .s3) .e (.L (.R (.R (.R (.L (.L (.L (.L (.R .stop)))))))))
  | .place .medium .s5 => .toChild (.slide .s6 .s5) .r270 (.L (.R (.R (.R (.L (.L (.L (.L (.R .stop)))))))))
  | .place .medium .s7 => .toChild (.place .medium .s2) .fd1 (.L (.R (.R (.R (.L (.L (.L (.R (.L .stop)))))))))
  | .place .medium .s8 => .toChild (.slide .s6 .s8) .r270 (.L (.R (.R (.R (.L (.L (.L (.R (.R .stop)))))))))
  | .place .small .s0 => .toChild (.place .medium .s0) .e (.L (.R (.R (.R (.L (.L (.R (.L (.L .stop)))))))))
  | .place .small .s2 => .toChild (.place .medium .s2) .fh (.L (.R (.R (.R (.L (.L (.R (.L (.R .stop)))))))))
  | .place .small .s3 => .toChild (.place .medium .s3) .e (.L (.R (.R (.R (.L (.L (.R (.R (.L .stop)))))))))
  | .place .small .s5 => .toChild (.place .medium .s5) .fh (.L (.R (.R (.R (.L (.L (.R (.R (.R .stop)))))))))
  | .place .small .s7 => .toChild (.place .medium .s7) .fd1 (.L (.R (.R (.R (.L (.R (.L (.L (.L .stop)))))))))
  | .place .small .s8 => .toChild (.place .medium .s8) .r270 (.L (.R (.R (.R (.L (.R (.L (.L (.R .stop)))))))))
  | .slide .s4 .s0 => .toChild (.place .medium .s4) .e (.L (.R (.R (.R (.L (.R (.L (.R (.L .stop)))))))))
  | .slide .s4 .s2 => .toChild (.place .medium .s4) .fh (.L (.R (.R (.R (.L (.R (.L (.R (.R .stop)))))))))
  | .slide .s4 .s3 => .toChild (.place .medium .s4) .fd1 (.L (.R (.R (.R (.L (.R (.R (.L (.L .stop)))))))))
  | .slide .s4 .s5 => .toChild (.place .medium .s4) .r270 (.L (.R (.R (.R (.L (.R (.R (.L (.R .stop)))))))))
  | .slide .s4 .s7 => .toChild (.place .medium .s4) .r90 (.L (.R (.R (.R (.L (.R (.R (.R (.L .stop)))))))))
  | .slide .s4 .s8 => .toChild (.place .medium .s4) .r270 (.L (.R (.R (.R (.L (.R (.R (.R (.R .stop)))))))))
  | _ => .toChild (.place .medium .s8) .e (.L (.R (.R (.L (.R (.R (.L (.L .stop)))))))))
private def w31 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .medium .s7) .e (.L (.R (.R (.R (.R .stop)))))
  | .place .large .s2 => .toChild (.place .medium .s6) .fh (.R (.L (.L (.L (.L (.L (.L (.L .stop))))))))
  | .place .large .s3 => .toChild (.place .medium .s5) .fd1 (.L (.R (.R (.R (.R .stop)))))
  | .place .large .s5 => .toChild (.place .medium .s3) .fh (.L (.R (.L (.L (.R (.R (.R (.L .stop))))))))
  | .place .large .s6 => .toChild (.place .medium .s2) .r90 (.R (.L (.L (.L (.L (.L (.L (.L .stop))))))))
  | .place .large .s7 => .toChild (.place .medium .s1) .r90 (.L (.R (.L (.L (.R (.R (.R (.L .stop))))))))
  | .place .medium .s1 => .toChild (.slide .s8 .s1) .e (.L (.R (.R (.L (.R (.L (.L (.R .stop))))))))
  | .place .medium .s2 => .toChild (.slide .s8 .s2) .e (.R (.L (.L (.L (.L (.L (.L (.R .stop))))))))
  | .place .medium .s3 => .toChild (.slide .s8 .s3) .fd1 (.L (.R (.R (.L (.R (.L (.L (.R .stop))))))))
  | .place .medium .s5 => .toChild (.slide .s8 .s5) .fh (.L (.R (.R (.R (.L (.L (.L (.R (.R .stop)))))))))
  | .place .medium .s6 => .toChild (.slide .s8 .s6) .r90 (.R (.L (.L (.L (.L (.L (.L (.R .stop))))))))
  | .place .medium .s7 => .toChild (.slide .s8 .s7) .r90 (.L (.R (.R (.R (.L (.L (.L (.R (.R .stop)))))))))
  | .place .small .s1 => .toChild (.place .medium .s1) .e (.R (.L (.L (.L (.L (.L (.R (.L .stop))))))))
  | .place .small .s2 => .toChild (.place .medium .s2) .e (.R (.L (.L (.L (.L (.L (.R (.R .stop))))))))
  | .place .small .s3 => .toChild (.place .medium .s3) .fd1 (.R (.L (.L (.L (.L (.L (.R (.L .stop))))))))
  | .place .small .s5 => .toChild (.place .medium .s5) .fh (.R (.L (.L (.L (.L (.R (.L (.L .stop))))))))
  | .place .small .s6 => .toChild (.place .medium .s6) .fd1 (.R (.L (.L (.L (.L (.L (.R (.R .stop))))))))
  | .place .small .s7 => .toChild (.place .medium .s7) .r90 (.R (.L (.L (.L (.L (.R (.L (.L .stop))))))))
  | _ => .oppWin (.place .medium .s4))
private def s1 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c4 := { l := .p2 } })
        (.leaf { c1 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 } }))
      (.node
        (.leaf { c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p2 } })
        (.leaf { c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1, l := .p2 } })))
    (.node
      (.node
        (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { l := .p1 }, c4 := { l := .p2 } })
        (.leaf { c1 := { l := .p1 }, c3 := { s := .p1, l := .p2 }, c4 := { l := .p2 } }))
      (.node
        (.leaf { c2 := { s := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p2 } })
        (.leaf { c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2 } }))))
  (.node
    (.node
      (.node
        (.leaf { c0 := { l := .p2 }, c1 := { l := .p1 }, c4 := { l := .p1 }, c7 := { m := .p2 } })
        (.leaf { c0 := { l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } }))
      (.node
        (.leaf { c1 := { l := .p1 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c7 := { m := .p2 } })
        (.leaf { c0 := { l := .p1 }, c2 := { m := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } })))
    (.node
      (.node
        (.leaf { c0 := { l := .p2 }, c1 := { m := .p1, l := .p2 }, c4 := { l := .p1 } })
        (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { l := .p2 }, c4 := { l := .p1 } }))
      (.node
        (.leaf { c1 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 } })
        (.leaf { c0 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } }))))
private def wt1 : BinTree (Move → DefWitness Move D4) :=
  (.node (.node (.node (.node (.leaf w16) (.leaf w17)) (.node (.leaf w18) (.leaf w19))) (.node (.node (.leaf w20) (.leaf w21)) (.node (.leaf w22) (.leaf w23)))) (.node (.node (.node (.leaf w24) (.leaf w25)) (.node (.leaf w26) (.leaf w27))) (.node (.node (.leaf w28) (.leaf w29)) (.node (.leaf w30) (.leaf w31)))))
private theorem s1_ok : s1.Forall (fun s => ¬ WinsIn gobbletGame 7 s) :=
  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer5.tree5 Layer5.tree5_ok s1 wt1 (by decide)

private def w32 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .medium .s7) .e (.R (.L (.L (.L (.L (.R (.L (.R .stop))))))))
  | .place .large .s2 => .toChild (.place .medium .s6) .fh (.R (.L (.L (.L (.L (.R (.R (.L .stop))))))))
  | .slide .s4 .s1 => .toChild (.place .large .s4) .e (.L (.L (.L (.R (.R (.L (.R (.L .stop))))))))
  | .slide .s4 .s2 => .toChild (.place .large .s4) .fh (.R (.L (.L (.L (.L (.R (.R (.R .stop))))))))
  | _ => .oppWin (.place .large .s2))
private def w33 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .medium .s8) .e (.R (.L (.L (.L (.R (.L (.L (.L .stop))))))))
  | .place .large .s1 => .toChild (.place .medium .s7) .e (.L (.R (.L (.L (.R (.R (.R (.R .stop))))))))
  | .slide .s4 .s0 => .toChild (.place .large .s4) .e (.L (.L (.L (.R (.R (.R (.R (.L .stop))))))))
  | .slide .s4 .s1 => .toChild (.place .large .s4) .e (.R (.L (.L (.L (.R (.L (.L (.R .stop))))))))
  | _ => .oppWin (.place .large .s1))
private def w34 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .medium .s7) .e (.R (.L (.L (.L (.R (.L (.R (.R .stop))))))))
  | .place .large .s2 => .toChild (.place .medium .s0) .fh (.R (.L (.L (.L (.R (.R (.L (.L .stop))))))))
  | .place .large .s3 => .toChild (.place .medium .s5) .fd1 (.L (.R (.L (.R (.L (.L (.L (.R .stop))))))))
  | .place .large .s5 => .toChild (.place .large .s3) .r270 (.R (.L (.L (.L (.R (.R (.L (.R .stop))))))))
  | .place .large .s7 => .toChild (.place .large .s0) .r90 (.R (.L (.L (.L (.R (.R (.R (.L .stop))))))))
  | .place .large .s8 => .toChild (.place .large .s0) .r270 (.R (.L (.L (.L (.R (.R (.R (.R .stop))))))))
  | .place .medium .s0 => .toChild (.place .large .s0) .e (.R (.L (.L (.R (.L (.L (.L (.L .stop))))))))
  | .place .medium .s2 => .toChild (.place .large .s2) .fh (.R (.L (.L (.L (.L (.L (.R (.L .stop))))))))
  | .place .medium .s3 => .toChild (.place .large .s3) .fd1 (.R (.L (.L (.R (.L (.L (.L (.R .stop))))))))
  | .place .medium .s5 => .toChild (.place .large .s5) .r270 (.L (.R (.R (.R (.L (.L (.R (.R (.R .stop)))))))))
  | .place .medium .s7 => .toChild (.place .large .s7) .r90 (.R (.L (.L (.R (.L (.L (.R (.L .stop))))))))
  | .place .medium .s8 => .toChild (.place .large .s0) .r270 (.R (.L (.L (.R (.L (.L (.R (.R .stop))))))))
  | .place .small .s0 => .toChild (.place .large .s0) .e (.R (.L (.L (.R (.L (.R (.L (.L .stop))))))))
  | .place .small .s2 => .toChild (.place .large .s2) .fh (.R (.L (.L (.R (.L (.R (.L (.R .stop))))))))
  | .place .small .s3 => .toChild (.place .large .s3) .fd1 (.R (.L (.L (.R (.L (.R (.R (.L .stop))))))))
  | .place .small .s5 => .toChild (.place .medium .s5) .r270 (.R (.L (.L (.R (.L (.R (.R (.R .stop))))))))
  | .place .small .s7 => .toChild (.place .medium .s7) .r90 (.R (.L (.L (.R (.R (.L (.L (.L .stop))))))))
  | .place .small .s8 => .toChild (.place .large .s0) .r270 (.R (.L (.L (.R (.R (.L (.L (.R .stop))))))))
  | .slide .s4 .s0 => .toChild (.place .large .s4) .e (.R (.L (.L (.R (.R (.L (.R (.L .stop))))))))
  | .slide .s4 .s1 => .toChild (.place .large .s4) .e (.R (.L (.L (.R (.R (.L (.R (.R .stop))))))))
  | .slide .s4 .s2 => .toChild (.place .large .s4) .fh (.R (.L (.L (.R (.R (.R (.L (.L .stop))))))))
  | .slide .s4 .s3 => .toChild (.place .large .s4) .fd1 (.R (.L (.L (.R (.R (.R (.L (.R .stop))))))))
  | .slide .s4 .s5 => .toChild (.place .large .s4) .r270 (.R (.L (.L (.R (.R (.R (.R (.L .stop))))))))
  | .slide .s4 .s7 => .toChild (.place .large .s4) .r90 (.R (.L (.L (.R (.R (.R (.R (.R .stop))))))))
  | .slide .s4 .s8 => .toChild (.place .large .s4) .r270 (.R (.L (.R (.L (.L (.L (.L (.L .stop))))))))
  | _ => .toChild (.place .medium .s8) .e (.R (.L (.L (.L (.R (.L (.R (.L .stop)))))))))
private def w35 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .medium .s2) .e (.R (.L (.R (.L (.L (.L (.L (.R .stop))))))))
  | .place .large .s1 => .toChild (.place .large .s7) .e (.R (.L (.R (.L (.L (.L (.R (.L .stop))))))))
  | .place .large .s2 => .toChild (.place .large .s6) .fh (.R (.L (.R (.L (.L (.L (.R (.R .stop))))))))
  | .place .large .s3 => .toChild (.place .large .s5) .fd1 (.R (.L (.R (.L (.L (.L (.R (.L .stop))))))))
  | .place .large .s5 => .toChild (.place .large .s3) .fh (.R (.L (.R (.L (.L (.R (.L (.L .stop))))))))
  | .place .large .s6 => .toChild (.place .large .s2) .r90 (.R (.L (.R (.L (.L (.L (.R (.R .stop))))))))
  | .place .large .s7 => .toChild (.place .large .s1) .r90 (.R (.L (.R (.L (.L (.R (.L (.L .stop))))))))
  | .place .medium .s1 => .toChild (.place .large .s1) .e (.L (.R (.R (.R (.L (.L (.R (.L (.R .stop)))))))))
  | .place .medium .s2 => .toChild (.place .large .s2) .fh (.R (.L (.R (.L (.L (.R (.L (.R .stop))))))))
  | .place .medium .s3 => .toChild (.place .large .s3) .fd1 (.L (.R (.R (.R (.L (.L (.R (.L (.R .stop)))))))))
  | .place .medium .s5 => .toChild (.place .large .s5) .fh (.R (.L (.R (.L (.L (.R (.R (.L .stop))))))))
  | .place .medium .s6 => .toChild (.place .large .s6) .r90 (.R (.L (.R (.L (.L (.R (.L (.R .stop))))))))
  | .place .medium .s7 => .toChild (.place .large .s7) .r90 (.R (.L (.R (.L (.L (.R (.R (.L .stop))))))))
  | .place .small .s1 => .toChild (.place .large .s1) .e (.R (.L (.R (.L (.L (.R (.R (.R .stop))))))))
  | .place .small .s2 => .toChild (.place .large .s2) .fh (.R (.L (.R (.L (.R (.L (.L (.L .stop))))))))
  | .place .small .s3 => .toChild (.place .large .s3) .fd1 (.R (.L (.R (.L (.L (.R (.R (.R .stop))))))))
  | .place .small .s5 => .toChild (.place .large .s5) .fh (.R (.L (.R (.L (.R (.L (.L (.R .stop))))))))
  | .place .small .s6 => .toChild (.place .large .s6) .r90 (.R (.L (.R (.L (.R (.L (.L (.L .stop))))))))
  | .place .small .s7 => .toChild (.place .large .s7) .r90 (.R (.L (.R (.L (.R (.L (.L (.R .stop))))))))
  | .slide .s4 .s0 => .toChild (.place .large .s4) .e (.R (.L (.R (.L (.R (.L (.R (.L .stop))))))))
  | _ => .oppWin (.place .large .s4))
private def w36 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .medium .s0) .fh (.R (.L (.R (.L (.R (.L (.R (.R .stop))))))))
  | .place .medium .s2 => .toChild (.slide .s6 .s2) .fh (.R (.L (.R (.L (.R (.R (.L (.L .stop))))))))
  | .slide .s1 .s2 => .toChild (.place .medium .s0) .fh (.L (.L (.R (.L (.R (.R (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s2))
private def w37 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .medium .s2) .e (.R (.L (.R (.L (.R (.L (.R (.R .stop))))))))
  | .place .large .s2 => .toChild (.place .medium .s1) .fh (.L (.L (.L (.L (.R (.L (.L (.L .stop))))))))
  | .place .large .s3 => .toChild (.place .medium .s6) .fd1 (.R (.L (.R (.L (.R (.L (.R (.R .stop))))))))
  | .place .large .s5 => .toChild (.place .medium .s2) .fh (.L (.L (.L (.L (.L (.R (.R (.R .stop))))))))
  | .place .large .s6 => .toChild (.place .medium .s3) .r90 (.L (.L (.L (.L (.R (.L (.L (.L .stop))))))))
  | .place .large .s7 => .toChild (.place .medium .s6) .r90 (.L (.L (.L (.L (.L (.R (.R (.R .stop))))))))
  | .place .medium .s1 => .toChild (.slide .s8 .s1) .e (.R (.L (.R (.L (.R (.R (.L (.R .stop))))))))
  | .place .medium .s2 => .toChild (.slide .s8 .s2) .e (.L (.L (.R (.L (.R (.R (.R (.L .stop))))))))
  | .place .medium .s3 => .toChild (.slide .s8 .s3) .fd1 (.R (.L (.R (.L (.R (.R (.L (.R .stop))))))))
  | .place .medium .s5 => .toChild (.place .medium .s2) .fh (.R (.L (.R (.L (.R (.R (.R (.L .stop))))))))
  | .place .medium .s6 => .toChild (.slide .s8 .s6) .fd1 (.L (.L (.R (.L (.R (.R (.R (.L .stop))))))))
  | .place .medium .s7 => .toChild (.place .medium .s6) .r90 (.R (.L (.R (.L (.R (.R (.R (.L .stop))))))))
  | .place .small .s1 => .toChild (.place .medium .s1) .e (.R (.L (.L (.R (.R (.R (.L (.L .stop))))))))
  | .place .small .s2 => .toChild (.place .medium .s2) .e (.R (.L (.R (.L (.R (.R (.R (.R .stop))))))))
  | .place .small .s3 => .toChild (.place .medium .s3) .fd1 (.R (.L (.L (.R (.R (.R (.L (.L .stop))))))))
  | .place .small .s5 => .toChild (.place .medium .s5) .fh (.R (.L (.R (.R (.L (.L (.L (.L .stop))))))))
  | .place .small .s6 => .toChild (.place .medium .s6) .fd1 (.R (.L (.R (.L (.R (.R (.R (.R .stop))))))))
  | .place .small .s7 => .toChild (.place .medium .s7) .r90 (.R (.L (.R (.R (.L (.L (.L (.L .stop))))))))
  | _ => .oppWin (.place .medium .s0))
private def w38 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .medium .s4) .fh (.R (.L (.R (.R (.L (.L (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s2))
private def w39 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .medium .s4) .e (.R (.L (.R (.R (.L (.L (.R (.L .stop))))))))
  | _ => .oppWin (.place .medium .s1))
private def w40 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s8 => .toChild (.place .medium .s2) .r270 (.R (.L (.R (.R (.L (.L (.R (.R .stop))))))))
  | _ => .oppWin (.place .medium .s8))
private def w41 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s6 => .toChild (.slide .s2 .s3) .fd1 (.L (.L (.L (.R (.L (.L (.R (.R .stop))))))))
  | .slide .s3 .s6 => .toChild (.place .medium .s8) .fd2 (.R (.L (.R (.R (.L (.R (.L (.L .stop))))))))
  | _ => .oppWin (.place .medium .s6))
private def w42 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.place .medium .s0) .e (.R (.L (.R (.R (.L (.R (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s4))
private def w43 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .medium .s4) .fh (.R (.L (.R (.R (.L (.R (.R (.L .stop))))))))
  | .place .medium .s2 => .toChild (.place .medium .s6) .e (.R (.L (.R (.R (.L (.R (.R (.R .stop))))))))
  | _ => .oppWin (.place .medium .s2))
private def w44 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .medium .s6) .e (.R (.L (.R (.R (.R (.L (.L (.L .stop))))))))
  | .place .medium .s1 => .toChild (.place .medium .s6) .e (.R (.L (.R (.R (.R (.L (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s1))
private def w45 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s8 => .toChild (.place .medium .s2) .r270 (.R (.L (.R (.R (.R (.L (.R (.L .stop))))))))
  | .place .medium .s8 => .toChild (.place .medium .s1) .fh (.R (.L (.R (.R (.R (.L (.R (.R .stop))))))))
  | _ => .oppWin (.place .medium .s8))
private def w46 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s6 => .toChild (.place .medium .s3) .fd1 (.L (.L (.L (.R (.L (.R (.R (.L .stop))))))))
  | .place .medium .s6 => .toChild (.place .medium .s3) .fd1 (.R (.L (.R (.R (.R (.R (.L (.L .stop))))))))
  | _ => .oppWin (.place .medium .s6))
private def w47 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.place .medium .s0) .e (.R (.L (.R (.R (.R (.R (.L (.R .stop))))))))
  | .place .medium .s4 => .toChild (.slide .s6 .s4) .e (.R (.L (.R (.R (.R (.R (.R (.L .stop))))))))
  | _ => .oppWin (.place .medium .s4))
private def s2 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2 }, c4 := { l := .p1 } })
        (.leaf { c0 := { s := .p1, m := .p2 }, c2 := { l := .p2 }, c4 := { l := .p1 } }))
      (.node
        (.leaf { c1 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 } })
        (.leaf { c0 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } })))
    (.node
      (.node
        (.leaf { c1 := { l := .p1 }, c4 := { l := .p2 }, c6 := { l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c4 := { l := .p2 }, c8 := { l := .p2 } }))
      (.node
        (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { m := .p1, l := .p2 } })
        (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 } }))))
  (.node
    (.node
      (.node
        (.leaf { c0 := { m := .p1, l := .p2 }, c4 := { m := .p1, l := .p2 } })
        (.leaf { c2 := { m := .p1, l := .p2 }, c3 := { m := .p1 }, c4 := { l := .p2 } }))
      (.node
        (.leaf { c2 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })
        (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { s := .p1, l := .p2 } })))
    (.node
      (.node
        (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { s := .p1, l := .p2 } })
        (.leaf { c0 := { m := .p1, l := .p2 }, c4 := { s := .p1, l := .p2 } }))
      (.node
        (.leaf { c2 := { m := .p1, l := .p2 }, c3 := { s := .p1 }, c4 := { l := .p2 } })
        (.leaf { c2 := { m := .p1, l := .p2 }, c6 := { s := .p1, l := .p2 } }))))
private def wt2 : BinTree (Move → DefWitness Move D4) :=
  (.node (.node (.node (.node (.leaf w32) (.leaf w33)) (.node (.leaf w34) (.leaf w35))) (.node (.node (.leaf w36) (.leaf w37)) (.node (.leaf w38) (.leaf w39)))) (.node (.node (.node (.leaf w40) (.leaf w41)) (.node (.leaf w42) (.leaf w43))) (.node (.node (.leaf w44) (.leaf w45)) (.node (.leaf w46) (.leaf w47)))))
private theorem s2_ok : s2.Forall (fun s => ¬ WinsIn gobbletGame 7 s) :=
  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer5.tree5 Layer5.tree5_ok s2 wt2 (by decide)

private def w48 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s7 => .toChild (.place .medium .s0) .r90 (.L (.L (.R (.R (.L (.R (.R (.R .stop))))))))
  | .slide .s3 .s7 => .toChild (.place .medium .s0) .fd1 (.R (.L (.R (.R (.R (.R (.R (.R .stop))))))))
  | _ => .oppWin (.place .medium .s7))
private def w49 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s7 => .toChild (.place .medium .s0) .r90 (.R (.R (.L (.L (.L (.L (.L (.L .stop))))))))
  | _ => .oppWin (.place .medium .s7))
private def w50 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s5 => .toChild (.slide .s3 .s2) .fh (.L (.L (.R (.R (.L (.R (.R (.L .stop))))))))
  | .slide .s2 .s5 => .toChild (.place .medium .s6) .fv (.R (.L (.R (.R (.R (.R (.R (.R .stop))))))))
  | _ => .oppWin (.place .medium .s5))
private def w51 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.place .medium .s0) .e (.R (.R (.L (.L (.L (.L (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s4))
private def w52 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .medium .s4) .fh (.R (.R (.L (.L (.L (.L (.R (.L .stop))))))))
  | .place .medium .s2 => .toChild (.place .medium .s3) .fh (.R (.R (.L (.L (.L (.L (.R (.R .stop))))))))
  | _ => .oppWin (.place .medium .s2))
private def w53 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s7 => .toChild (.place .medium .s0) .r90 (.L (.L (.R (.R (.R (.L (.R (.L .stop))))))))
  | .place .medium .s7 => .toChild (.place .medium .s0) .fd1 (.R (.R (.L (.L (.L (.R (.L (.L .stop))))))))
  | _ => .oppWin (.place .medium .s7))
private def w54 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s7 => .toChild (.place .medium .s0) .r90 (.R (.R (.L (.L (.L (.R (.L (.R .stop))))))))
  | .place .medium .s7 => .toChild (.place .medium .s0) .fd1 (.R (.R (.L (.L (.L (.R (.R (.L .stop))))))))
  | _ => .oppWin (.place .medium .s7))
private def w55 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s5 => .toChild (.place .medium .s2) .fh (.L (.L (.R (.R (.R (.L (.L (.R .stop))))))))
  | .place .medium .s5 => .toChild (.place .medium .s2) .fh (.R (.R (.L (.L (.L (.R (.R (.R .stop))))))))
  | _ => .oppWin (.place .medium .s5))
private def w56 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.place .medium .s0) .e (.R (.R (.L (.L (.R (.L (.L (.L .stop))))))))
  | .place .medium .s4 => .toChild (.place .medium .s0) .e (.R (.R (.L (.L (.R (.L (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s4))
private def w57 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s6 => .toChild (.place .medium .s3) .fd1 (.R (.R (.L (.L (.R (.L (.R (.L .stop))))))))
  | .place .medium .s6 => .toChild (.slide .s2 .s6) .fd1 (.R (.R (.L (.L (.R (.L (.R (.R .stop))))))))
  | .slide .s0 .s6 => .toChild (.place .medium .s8) .fv (.R (.R (.L (.L (.R (.R (.L (.L .stop))))))))
  | _ => .oppWin (.place .medium .s6))
private def w58 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s8 => .toChild (.place .medium .s2) .r270 (.R (.R (.L (.L (.R (.R (.L (.R .stop))))))))
  | .place .medium .s8 => .toChild (.place .medium .s6) .r270 (.R (.R (.L (.L (.R (.R (.R (.L .stop))))))))
  | .slide .s1 .s8 => .toChild (.place .medium .s2) .fd2 (.R (.R (.L (.L (.R (.R (.L (.L .stop))))))))
  | _ => .oppWin (.place .medium .s8))
private def w59 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s8 => .toChild (.place .medium .s2) .r270 (.R (.R (.L (.L (.R (.R (.R (.R .stop))))))))
  | .place .medium .s8 => .toChild (.slide .s0 .s8) .r270 (.R (.L (.R (.R (.R (.R (.R (.L .stop))))))))
  | _ => .oppWin (.place .medium .s8))
private def w60 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s7 => .toChild (.place .medium .s0) .r90 (.R (.R (.L (.R (.L (.L (.L (.L .stop))))))))
  | .place .medium .s7 => .toChild (.place .medium .s0) .r90 (.R (.R (.L (.R (.L (.L (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s7))
private def w61 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s8 => .toChild (.place .medium .s4) .r270 (.R (.R (.L (.R (.L (.L (.R (.L .stop))))))))
  | .place .medium .s8 => .toChild (.slide .s5 .s8) .fh (.R (.R (.L (.R (.L (.L (.R (.R .stop))))))))
  | .slide .s0 .s8 => .toChild (.place .medium .s4) .fd2 (.R (.R (.L (.R (.L (.R (.L (.L .stop))))))))
  | _ => .oppWin (.place .medium .s8))
private def w62 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .large .s7) .e (.R (.R (.L (.R (.L (.R (.L (.R .stop))))))))
  | .place .large .s2 => .toChild (.place .large .s6) .fh (.R (.R (.L (.R (.L (.R (.R (.L .stop))))))))
  | .place .large .s3 => .toChild (.place .large .s5) .fd1 (.R (.R (.L (.R (.L (.R (.L (.R .stop))))))))
  | .place .large .s5 => .toChild (.place .medium .s3) .fh (.R (.R (.L (.R (.L (.R (.R (.R .stop))))))))
  | .place .large .s6 => .toChild (.place .large .s2) .r90 (.R (.R (.L (.R (.L (.R (.R (.L .stop))))))))
  | .place .large .s7 => .toChild (.place .medium .s1) .r90 (.R (.R (.L (.R (.L (.R (.R (.R .stop))))))))
  | .place .large .s8 => .toChild (.place .medium .s3) .fv (.R (.R (.L (.R (.R (.L (.L (.L .stop))))))))
  | .place .medium .s1 => .toChild (.place .large .s7) .e (.R (.R (.L (.R (.R (.L (.L (.R .stop))))))))
  | .place .medium .s2 => .toChild (.place .large .s2) .fh (.R (.R (.L (.R (.R (.L (.R (.L .stop))))))))
  | .place .medium .s3 => .toChild (.place .large .s5) .fd1 (.R (.R (.L (.R (.R (.L (.L (.R .stop))))))))
  | .place .medium .s5 => .toChild (.place .large .s5) .fh (.R (.R (.L (.R (.R (.L (.R (.R .stop))))))))
  | .place .medium .s6 => .toChild (.place .large .s6) .r90 (.R (.R (.L (.R (.R (.L (.R (.L .stop))))))))
  | .place .medium .s7 => .toChild (.place .large .s7) .r90 (.R (.R (.L (.R (.R (.L (.R (.R .stop))))))))
  | .place .small .s1 => .toChild (.place .medium .s1) .e (.R (.R (.L (.R (.R (.R (.L (.L .stop))))))))
  | .place .small .s2 => .toChild (.place .large .s2) .fh (.R (.R (.L (.R (.R (.R (.L (.R .stop))))))))
  | .place .small .s3 => .toChild (.place .medium .s3) .fd1 (.R (.R (.L (.R (.R (.R (.L (.L .stop))))))))
  | .place .small .s5 => .toChild (.place .large .s5) .fh (.R (.R (.L (.R (.R (.R (.R (.L .stop))))))))
  | .place .small .s6 => .toChild (.place .large .s6) .r90 (.R (.R (.L (.R (.R (.R (.L (.R .stop))))))))
  | .place .small .s7 => .toChild (.place .large .s7) .r90 (.R (.R (.L (.R (.R (.R (.R (.L .stop))))))))
  | .slide .s4 .s8 => .toChild (.place .large .s4) .r270 (.R (.R (.L (.R (.R (.R (.R (.R .stop))))))))
  | _ => .oppWin (.place .large .s4))
private def w63 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s6 => .toChild (.slide .s4 .s0) .fd1 (.L (.L (.R (.L (.L (.R (.R (.R .stop))))))))
  | .place .medium .s6 => .toChild (.slide .s2 .s6) .fd1 (.R (.R (.R (.L (.L (.L (.L (.L .stop))))))))
  | .slide .s3 .s6 => .toChild (.place .medium .s5) .r180 (.R (.R (.R (.L (.L (.L (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s6))
private def s3 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.leaf { c1 := { m := .p1, l := .p2 }, c3 := { m := .p1 }, c4 := { l := .p2 } })
        (.leaf { c1 := { m := .p1, l := .p2 }, c4 := { m := .p1, l := .p2 } }))
      (.node
        (.leaf { c2 := { m := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 } })
        (.leaf { c3 := { m := .p1, l := .p2 }, c5 := { m := .p1, l := .p2 } })))
    (.node
      (.node
        (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { m := .p1, l := .p2 } })
        (.leaf { c1 := { m := .p1, l := .p2 }, c3 := { s := .p1 }, c4 := { l := .p2 } }))
      (.node
        (.leaf { c1 := { m := .p1, l := .p2 }, c4 := { s := .p1, l := .p2 } })
        (.leaf { c2 := { s := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 } }))))
  (.node
    (.node
      (.node
        (.leaf { c3 := { m := .p1, l := .p2 }, c5 := { s := .p1, l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c2 := { l := .p2 }, c4 := { m := .p1, l := .p2 } }))
      (.node
        (.leaf { c0 := { l := .p2 }, c1 := { l := .p1 }, c4 := { m := .p1, l := .p2 } })
        (.leaf { c0 := { s := .p1, l := .p2 }, c4 := { m := .p1, l := .p2 } })))
    (.node
      (.node
        (.leaf { c1 := { s := .p1, l := .p2 }, c4 := { m := .p1, l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c2 := { s := .p1, l := .p2 }, c5 := { l := .p2 } }))
      (.node
        (.leaf { c0 := { s := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } })
        (.leaf { c2 := { s := .p1, l := .p2 }, c3 := { m := .p1 }, c4 := { l := .p2 } }))))
private def wt3 : BinTree (Move → DefWitness Move D4) :=
  (.node (.node (.node (.node (.leaf w48) (.leaf w49)) (.node (.leaf w50) (.leaf w51))) (.node (.node (.leaf w52) (.leaf w53)) (.node (.leaf w54) (.leaf w55)))) (.node (.node (.node (.leaf w56) (.leaf w57)) (.node (.leaf w58) (.leaf w59))) (.node (.node (.leaf w60) (.leaf w61)) (.node (.leaf w62) (.leaf w63)))))
private theorem s3_ok : s3.Forall (fun s => ¬ WinsIn gobbletGame 7 s) :=
  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer5.tree5 Layer5.tree5_ok s3 wt3 (by decide)

private def w64 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .medium .s4) .fh (.R (.R (.R (.L (.L (.L (.R (.L .stop))))))))
  | .place .medium .s2 => .toChild (.place .medium .s6) .fh (.R (.R (.R (.L (.L (.L (.R (.R .stop))))))))
  | _ => .oppWin (.place .medium .s2))
private def w65 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .medium .s6) .e (.R (.R (.R (.L (.L (.R (.L (.L .stop))))))))
  | .place .medium .s1 => .toChild (.place .medium .s6) .e (.R (.R (.R (.L (.L (.R (.L (.R .stop))))))))
  | _ => .oppWin (.place .medium .s1))
private def w66 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s8 => .toChild (.place .medium .s2) .r270 (.R (.R (.R (.L (.L (.R (.R (.L .stop))))))))
  | .place .medium .s8 => .toChild (.place .medium .s1) .r270 (.R (.R (.R (.L (.L (.R (.R (.R .stop))))))))
  | _ => .oppWin (.place .medium .s8))
private def w67 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s6 => .toChild (.place .medium .s3) .fd1 (.L (.L (.R (.L (.R (.L (.R (.L .stop))))))))
  | .place .medium .s6 => .toChild (.place .medium .s3) .fd1 (.R (.R (.R (.L (.R (.L (.L (.L .stop))))))))
  | _ => .oppWin (.place .medium .s6))
private def w68 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.place .medium .s0) .e (.R (.R (.R (.L (.R (.L (.L (.R .stop))))))))
  | .place .medium .s4 => .toChild (.slide .s2 .s4) .r180 (.R (.R (.R (.L (.R (.L (.R (.L .stop))))))))
  | _ => .oppWin (.place .medium .s4))
private def w69 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .medium .s2) .e (.L (.L (.L (.R (.R (.L (.L (.L .stop))))))))
  | .place .large .s2 => .toChild (.place .medium .s0) .fh (.L (.L (.L (.R (.R (.L (.L (.L .stop))))))))
  | .place .large .s3 => .toChild (.place .large .s0) .e (.R (.R (.R (.L (.R (.L (.R (.R .stop))))))))
  | .place .large .s5 => .toChild (.place .large .s2) .fh (.R (.R (.R (.L (.R (.L (.R (.R .stop))))))))
  | .place .large .s6 => .toChild (.place .large .s0) .fd1 (.R (.R (.R (.L (.R (.R (.L (.L .stop))))))))
  | .place .large .s7 => .toChild (.place .large .s3) .fd1 (.L (.R (.L (.L (.L (.L (.R (.R .stop))))))))
  | .place .large .s8 => .toChild (.place .large .s2) .r270 (.R (.R (.R (.L (.R (.R (.L (.L .stop))))))))
  | .place .medium .s0 => .toChild (.place .large .s0) .e (.R (.R (.R (.L (.R (.R (.L (.R .stop))))))))
  | .place .medium .s2 => .toChild (.place .large .s2) .fh (.R (.R (.R (.L (.R (.R (.L (.R .stop))))))))
  | .place .medium .s3 => .toChild (.place .large .s3) .e (.R (.R (.R (.L (.R (.R (.R (.L .stop))))))))
  | .place .medium .s5 => .toChild (.place .large .s5) .fh (.R (.R (.R (.L (.R (.R (.R (.L .stop))))))))
  | .place .medium .s6 => .toChild (.place .large .s6) .fd1 (.R (.R (.R (.L (.R (.R (.R (.R .stop))))))))
  | .place .medium .s7 => .toChild (.place .large .s7) .r270 (.R (.R (.R (.R (.L (.L (.L (.L (.L .stop)))))))))
  | .place .medium .s8 => .toChild (.place .large .s8) .r270 (.R (.R (.R (.L (.R (.R (.R (.R .stop))))))))
  | .place .small .s0 => .toChild (.place .large .s0) .e (.R (.R (.R (.R (.L (.L (.L (.L (.R .stop)))))))))
  | .place .small .s2 => .toChild (.place .large .s2) .fh (.R (.R (.R (.R (.L (.L (.L (.L (.R .stop)))))))))
  | .place .small .s3 => .toChild (.place .large .s3) .e (.R (.R (.R (.R (.L (.L (.L (.R (.L .stop)))))))))
  | .place .small .s5 => .toChild (.place .large .s5) .fh (.R (.R (.R (.R (.L (.L (.L (.R (.L .stop)))))))))
  | .place .small .s6 => .toChild (.place .large .s6) .fd1 (.R (.R (.R (.R (.L (.L (.L (.R (.R .stop)))))))))
  | .place .small .s7 => .toChild (.place .large .s7) .r270 (.R (.R (.R (.R (.L (.L (.R (.L (.L .stop)))))))))
  | .place .small .s8 => .toChild (.place .large .s8) .r270 (.R (.R (.R (.R (.L (.L (.L (.R (.R .stop)))))))))
  | .slide .s1 .s7 => .toChild (.place .large .s0) .r90 (.L (.L (.L (.R (.R (.L (.R (.R .stop))))))))
  | _ => .oppWin (.place .large .s7))
private def w70 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s3 => .toChild (.place .large .s0) .fd1 (.R (.R (.R (.L (.R (.L (.R (.R .stop))))))))
  | .place .large .s5 => .toChild (.place .large .s0) .fh (.L (.R (.L (.L (.L (.L (.R (.L .stop))))))))
  | .slide .s1 .s3 => .toChild (.place .large .s6) .r90 (.L (.L (.L (.R (.R (.L (.R (.L .stop))))))))
  | .slide .s1 .s5 => .toChild (.place .large .s6) .r180 (.L (.L (.L (.R (.R (.L (.R (.R .stop))))))))
  | _ => .oppWin (.place .large .s5))
private def w71 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s3 => .toChild (.place .large .s0) .e (.R (.R (.R (.L (.R (.R (.L (.L .stop))))))))
  | .place .large .s5 => .toChild (.place .large .s8) .fh (.L (.R (.L (.L (.L (.L (.L (.R .stop))))))))
  | .slide .s2 .s3 => .toChild (.place .large .s6) .r90 (.L (.L (.L (.R (.R (.L (.R (.L .stop))))))))
  | .slide .s2 .s5 => .toChild (.place .large .s6) .r180 (.L (.L (.L (.R (.R (.L (.R (.R .stop))))))))
  | _ => .oppWin (.place .large .s5))
private def w72 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .large .s4) .e (.R (.R (.R (.L (.R (.R (.L (.R .stop))))))))
  | .place .large .s2 => .toChild (.place .large .s4) .fh (.R (.R (.R (.R (.L (.L (.R (.L (.R .stop)))))))))
  | _ => .oppWin (.place .large .s2))
private def w73 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s3 => .toChild (.place .large .s1) .fd1 (.R (.R (.R (.L (.R (.R (.R (.L .stop))))))))
  | .place .large .s5 => .toChild (.place .large .s0) .fh (.L (.R (.L (.L (.L (.R (.L (.R .stop))))))))
  | _ => .oppWin (.place .large .s5))
private def w74 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .large .s0) .e (.R (.R (.R (.R (.L (.L (.R (.R (.L .stop)))))))))
  | .place .large .s7 => .toChild (.place .large .s0) .r90 (.R (.R (.R (.R (.L (.L (.R (.R (.R .stop)))))))))
  | _ => .oppWin (.place .large .s7))
private def w75 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s3 => .toChild (.place .large .s2) .e (.R (.R (.R (.L (.R (.R (.R (.R .stop))))))))
  | .place .large .s5 => .toChild (.place .large .s2) .fh (.L (.R (.L (.L (.L (.R (.L (.L .stop))))))))
  | _ => .oppWin (.place .large .s5))
private def w76 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.place .large .s0) .e (.R (.L (.L (.R (.L (.L (.R (.L .stop))))))))
  | .place .large .s5 => .toChild (.place .large .s4) .r180 (.R (.R (.R (.R (.L (.L (.L (.L (.L .stop)))))))))
  | _ => .oppWin (.place .large .s4))
private def w77 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .large .s4) .e (.R (.R (.R (.R (.L (.L (.L (.L (.R .stop)))))))))
  | .place .large .s2 => .toChild (.place .large .s4) .fh (.R (.R (.R (.R (.L (.R (.L (.L (.L .stop)))))))))
  | _ => .oppWin (.place .large .s2))
private def w78 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .large .s3) .e (.R (.R (.R (.R (.L (.L (.L (.R (.L .stop)))))))))
  | .place .large .s7 => .toChild (.place .large .s0) .r90 (.L (.R (.L (.L (.R (.L (.L (.L .stop))))))))
  | _ => .oppWin (.place .large .s7))
private def w79 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .toChild (.place .large .s0) .e (.R (.R (.R (.R (.L (.R (.L (.L (.R .stop)))))))))
  | .place .large .s7 => .toChild (.place .large .s0) .r90 (.R (.R (.R (.R (.L (.R (.L (.R (.L .stop)))))))))
  | _ => .oppWin (.place .large .s7))
private def s4 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { s := .p1, l := .p2 } })
        (.leaf { c0 := { s := .p1, l := .p2 }, c2 := { s := .p1, l := .p2 } }))
      (.node
        (.leaf { c0 := { s := .p1, l := .p2 }, c4 := { s := .p1, l := .p2 } })
        (.leaf { c2 := { s := .p1, l := .p2 }, c3 := { s := .p1 }, c4 := { l := .p2 } })))
    (.node
      (.node
        (.leaf { c2 := { s := .p1, l := .p2 }, c6 := { s := .p1, l := .p2 } })
        (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 } }))
      (.node
        (.leaf { c1 := { l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p2 } })
        (.leaf { c2 := { l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p2 } }))))
  (.node
    (.node
      (.node
        (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { s := .p1, m := .p2 } })
        (.leaf { c1 := { m := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p2 } }))
      (.node
        (.leaf { c1 := { s := .p1, m := .p2 }, c4 := { m := .p1, l := .p2 } })
        (.leaf { c2 := { m := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p2 } })))
    (.node
      (.node
        (.leaf { c3 := { m := .p1, l := .p2 }, c5 := { s := .p1, m := .p2 } })
        (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { s := .p1, m := .p2 } }))
      (.node
        (.leaf { c1 := { s := .p1, m := .p2 }, c3 := { s := .p1 }, c4 := { l := .p2 } })
        (.leaf { c1 := { s := .p1, m := .p2 }, c4 := { s := .p1, l := .p2 } }))))
private def wt4 : BinTree (Move → DefWitness Move D4) :=
  (.node (.node (.node (.node (.leaf w64) (.leaf w65)) (.node (.leaf w66) (.leaf w67))) (.node (.node (.leaf w68) (.leaf w69)) (.node (.leaf w70) (.leaf w71)))) (.node (.node (.node (.leaf w72) (.leaf w73)) (.node (.leaf w74) (.leaf w75))) (.node (.node (.leaf w76) (.leaf w77)) (.node (.leaf w78) (.leaf w79)))))
private theorem s4_ok : s4.Forall (fun s => ¬ WinsIn gobbletGame 7 s) :=
  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer5.tree5 Layer5.tree5_ok s4 wt4 (by decide)

private def w80 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s3 => .toChild (.place .large .s2) .e (.R (.R (.R (.R (.L (.L (.L (.R (.R .stop)))))))))
  | .place .large .s5 => .toChild (.place .large .s2) .fh (.L (.R (.L (.L (.L (.R (.R (.R .stop))))))))
  | _ => .oppWin (.place .large .s5))
private def w81 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.place .large .s2) .e (.R (.R (.R (.R (.L (.R (.L (.R (.R .stop)))))))))
  | .place .large .s5 => .toChild (.place .large .s4) .r180 (.R (.R (.R (.R (.L (.L (.R (.L (.L .stop)))))))))
  | _ => .oppWin (.place .large .s4))
private def w82 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s6 => .toChild (.place .medium .s3) .fd1 (.R (.R (.R (.R (.L (.R (.R (.L (.L .stop)))))))))
  | .place .medium .s6 => .toChild (.slide .s2 .s3) .fd1 (.R (.R (.R (.R (.L (.R (.R (.L (.R .stop)))))))))
  | .slide .s0 .s6 => .toChild (.place .medium .s8) .fv (.R (.R (.R (.R (.L (.R (.R (.R (.L .stop)))))))))
  | _ => .oppWin (.place .medium .s6))
private def w83 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s8 => .toChild (.place .medium .s2) .r270 (.R (.R (.R (.R (.L (.R (.R (.R (.R .stop)))))))))
  | .place .medium .s8 => .toChild (.place .medium .s3) .r270 (.R (.R (.R (.R (.R .stop)))))
  | .slide .s1 .s8 => .toChild (.place .medium .s2) .fd2 (.R (.R (.R (.R (.L (.R (.R (.R (.L .stop)))))))))
  | _ => .oppWin (.place .medium .s8))
private def s5 : BinTree Board :=
  .node
  (.node
    (.leaf { c2 := { s := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p2 } })
    (.leaf { c3 := { s := .p1, l := .p2 }, c5 := { s := .p1, m := .p2 } }))
  (.node
    (.leaf { c0 := { l := .p1 }, c2 := { l := .p2 }, c4 := { s := .p1, l := .p2 } })
    (.leaf { c0 := { l := .p2 }, c1 := { l := .p1 }, c4 := { s := .p1, l := .p2 } }))
private def wt5 : BinTree (Move → DefWitness Move D4) :=
  (.node (.node (.leaf w80) (.leaf w81)) (.node (.leaf w82) (.leaf w83)))
private theorem s5_ok : s5.Forall (fun s => ¬ WinsIn gobbletGame 7 s) :=
  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer5.tree5 Layer5.tree5_ok s5 wt5 (by decide)

def tree7 : BinTree Board := (.node (.node s0 (.node s1 s2)) (.node s3 (.node s4 s5)))

theorem tree7_ok : tree7.Forall (fun s => ¬ WinsIn gobbletGame 7 s) :=
  ⟨⟨s0_ok, ⟨s1_ok, s2_ok⟩⟩, ⟨s3_ok, ⟨s4_ok, s5_ok⟩⟩⟩

end Games.GobbletGobblers.LowerBound.Layer7
