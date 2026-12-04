/-
# Gobblet Gobblers Lower Bound — Layer3C (Depth 3)

Verifies `¬ WinsIn gobbletGame 3 s` for 143 canonical positions.
-/

import Games.GobbletGobblers.LowerBound.Layer1

namespace Games.GobbletGobblers.LowerBound.Layer3C

open GameTheory

private def w0 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s2 .s4 => .oppWin (.place .small .s8)
  | .slide .s2 .s8 => .oppWin (.place .small .s1)
  | .slide .s3 .s4 => .toChild (.slide .s0 .s6) .r270 (.L (.R (.R (.L (.R (.R (.L (.R (.R (.L .stop))))))))))
  | .slide .s3 .s8 => .oppWin (.place .small .s3)
  | _ => .oppWin (.slide .s5 .s8))
private def w1 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s2 .s0 => .oppWin (.slide .s8 .s7)
  | .slide .s2 .s4 => .oppWin (.place .small .s0)
  | .slide .s6 .s0 => .oppWin (.slide .s8 .s7)
  | .slide .s6 .s4 => .toChild (.slide .s8 .s6) .fh (.L (.R (.R (.L (.R (.R (.L (.R (.R (.L .stop))))))))))
  | _ => .oppWin (.slide .s1 .s0))
private def w2 : Move → DefWitness Move D4 :=
  (fun
  | .place .small .s5 => .toChild (.place .medium .s5) .e (.L (.R (.R (.R (.L (.L (.L (.L (.R (.R .stop))))))))))
  | .place .small .s6 => .toChild (.place .medium .s6) .fd1 (.L (.R (.R (.R (.L (.L (.L (.L (.R (.L .stop))))))))))
  | .place .small .s7 => .toChild (.place .medium .s7) .fd1 (.L (.R (.R (.R (.L (.L (.L (.L (.R (.R .stop))))))))))
  | .slide .s0 .s2 => .toChild (.place .medium .s6) .e (.L (.R (.R (.R (.L (.L (.L (.R (.L (.L .stop))))))))))
  | .slide .s0 .s5 => .toChild (.place .medium .s0) .fh (.L (.R (.R (.R (.L (.L (.L (.R (.L (.R .stop))))))))))
  | .slide .s0 .s6 => .toChild (.place .medium .s2) .fd1 (.L (.R (.R (.R (.L (.L (.L (.R (.L (.L .stop))))))))))
  | .slide .s0 .s7 => .toChild (.place .medium .s0) .r90 (.L (.R (.R (.R (.L (.L (.L (.R (.L (.R .stop))))))))))
  | .slide .s0 .s8 => .toChild (.place .medium .s0) .r90 (.L (.R (.R (.R (.L (.L (.L (.R (.R (.L .stop))))))))))
  | .slide .s4 .s2 => .toChild (.place .medium .s4) .e (.L (.R (.R (.R (.L (.L (.L (.R (.R (.R .stop))))))))))
  | .slide .s4 .s5 => .toChild (.place .medium .s4) .fh (.L (.R (.R (.R (.L (.L (.R (.L (.L (.L .stop))))))))))
  | .slide .s4 .s6 => .toChild (.place .medium .s4) .fd1 (.L (.R (.R (.R (.L (.L (.L (.R (.R (.R .stop))))))))))
  | .slide .s4 .s7 => .toChild (.place .medium .s4) .r90 (.L (.R (.R (.R (.L (.L (.R (.L (.L (.L .stop))))))))))
  | .slide .s4 .s8 => .toChild (.place .medium .s4) .r90 (.L (.R (.R (.R (.L (.L (.R (.L (.L (.R .stop))))))))))
  | _ => .toChild (.place .medium .s2) .e (.L (.R (.R (.R (.L (.L (.L (.L (.R (.L .stop)))))))))))
private def w3 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s2 .s0 => .toChild (.place .medium .s8) .fd1 (.L (.R (.R (.R (.L (.L (.R (.L (.R (.L .stop))))))))))
  | .slide .s2 .s6 => .toChild (.place .medium .s2) .fd1 (.L (.R (.R (.R (.L (.L (.R (.L (.R (.R .stop))))))))))
  | .slide .s4 .s0 => .toChild (.place .medium .s4) .e (.L (.R (.R (.R (.L (.L (.R (.R (.L (.L .stop))))))))))
  | .slide .s4 .s6 => .toChild (.place .medium .s4) .fd1 (.L (.R (.R (.R (.L (.L (.R (.R (.L (.R .stop))))))))))
  | _ => .oppWin (.place .medium .s0))
private def w4 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s3 .s0 => .oppWin (.place .medium .s8)
  | .slide .s3 .s2 => .toChild (.place .medium .s6) .r270 (.L (.L (.R (.L (.R (.L (.L (.R (.L (.L .stop))))))))))
  | .slide .s3 .s6 => .oppWin (.place .medium .s8)
  | .slide .s3 .s7 => .oppWin (.place .medium .s8)
  | .slide .s4 .s0 => .oppWin (.place .medium .s8)
  | .slide .s4 .s2 => .toChild (.place .medium .s4) .e (.L (.L (.R (.L (.R (.L (.L (.R (.R (.L .stop))))))))))
  | .slide .s4 .s7 => .oppWin (.place .medium .s8)
  | _ => .oppWin (.place .medium .s0))
private def w5 : Move → DefWitness Move D4 :=
  (fun
  | .place .small .s7 => .oppWin (.place .medium .s8)
  | .place .small .s8 => .oppWin (.place .medium .s8)
  | .slide .s4 .s0 => .oppWin (.place .medium .s8)
  | .slide .s4 .s2 => .toChild (.place .medium .s4) .e (.L (.L (.R (.L (.R (.L (.L (.R (.L (.R .stop))))))))))
  | .slide .s4 .s7 => .oppWin (.place .medium .s8)
  | .slide .s6 .s0 => .oppWin (.place .medium .s8)
  | .slide .s6 .s2 => .toChild (.place .medium .s6) .r270 (.L (.L (.R (.L (.R (.L (.L (.R (.L (.L .stop))))))))))
  | .slide .s6 .s7 => .oppWin (.place .medium .s8)
  | _ => .oppWin (.place .medium .s0))
private def w6 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .medium .s8) .e (.L (.R (.R (.R (.L (.L (.R (.R (.R (.L .stop))))))))))
  | .place .large .s2 => .oppWin (.place .medium .s6)
  | .place .large .s7 => .oppWin (.place .medium .s6)
  | .place .small .s6 => .oppWin (.place .medium .s6)
  | .place .small .s7 => .oppWin (.place .medium .s6)
  | .slide .s4 .s0 => .toChild (.place .medium .s4) .e (.L (.R (.R (.R (.L (.L (.R (.R (.R (.R .stop))))))))))
  | .slide .s4 .s2 => .oppWin (.place .medium .s6)
  | .slide .s4 .s7 => .oppWin (.place .medium .s6)
  | _ => .oppWin (.place .medium .s2))
private def w7 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .medium .s8) .e (.L (.R (.R (.R (.L (.L (.L (.L (.R (.L .stop))))))))))
  | .place .large .s2 => .toChild (.place .medium .s6) .e (.L (.R (.R (.R (.L (.R (.L (.L (.L (.L .stop))))))))))
  | .slide .s4 .s0 => .toChild (.place .medium .s4) .e (.L (.R (.R (.R (.L (.R (.L (.L (.L (.R .stop))))))))))
  | .slide .s4 .s2 => .toChild (.place .medium .s4) .e (.L (.R (.R (.R (.L (.R (.L (.L (.R (.L .stop))))))))))
  | _ => .oppWin (.place .medium .s0))
private def w8 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .medium .s8) .e (.L (.R (.R (.R (.L (.R (.L (.L (.R (.R .stop))))))))))
  | .place .large .s2 => .oppWin (.place .medium .s6)
  | .place .large .s7 => .oppWin (.place .medium .s6)
  | .slide .s4 .s0 => .toChild (.place .medium .s4) .e (.L (.R (.R (.R (.L (.R (.L (.R (.L (.L .stop))))))))))
  | .slide .s4 .s2 => .oppWin (.place .medium .s6)
  | .slide .s4 .s7 => .oppWin (.place .medium .s6)
  | .slide .s5 .s6 => .oppWin (.place .medium .s6)
  | .slide .s5 .s7 => .oppWin (.place .medium .s6)
  | _ => .oppWin (.place .medium .s2))
private def w9 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .medium .s0) .e (.L (.R (.R (.R (.L (.R (.L (.R (.R (.L .stop))))))))))
  | .place .large .s3 => .toChild (.place .medium .s2) .e (.L (.R (.R (.R (.L (.R (.L (.R (.R (.R .stop))))))))))
  | .place .large .s6 => .toChild (.place .medium .s2) .e (.L (.R (.R (.R (.L (.R (.R (.L (.L (.L .stop))))))))))
  | .place .large .s7 => .toChild (.place .medium .s2) .fd2 (.L (.R (.R (.R (.L (.R (.L (.R (.R (.R .stop))))))))))
  | .place .large .s8 => .toChild (.place .medium .s0) .fd2 (.L (.R (.R (.R (.L (.R (.L (.R (.L (.R .stop))))))))))
  | .place .small .s0 => .toChild (.place .medium .s0) .e (.L (.R (.R (.R (.L (.R (.R (.L (.L (.R .stop))))))))))
  | .place .small .s2 => .toChild (.place .medium .s2) .e (.L (.R (.R (.R (.L (.R (.R (.L (.R (.L .stop))))))))))
  | .place .small .s3 => .toChild (.place .medium .s2) .e (.L (.R (.R (.R (.L (.R (.R (.L (.R (.R .stop))))))))))
  | .place .small .s7 => .toChild (.place .medium .s2) .fd2 (.L (.R (.R (.R (.L (.R (.R (.L (.R (.R .stop))))))))))
  | .place .small .s8 => .toChild (.place .medium .s8) .fd2 (.L (.R (.R (.R (.L (.R (.R (.L (.L (.R .stop))))))))))
  | .slide .s4 .s0 => .toChild (.place .medium .s4) .e (.L (.R (.R (.R (.L (.R (.R (.R (.L (.L .stop))))))))))
  | .slide .s4 .s2 => .toChild (.place .medium .s4) .e (.L (.R (.R (.R (.L (.R (.R (.R (.L (.R .stop))))))))))
  | .slide .s4 .s3 => .toChild (.place .medium .s4) .e (.L (.R (.R (.R (.L (.R (.R (.R (.R (.L .stop))))))))))
  | .slide .s4 .s6 => .toChild (.place .medium .s4) .e (.L (.R (.R (.R (.L (.R (.R (.R (.R (.R .stop))))))))))
  | .slide .s4 .s7 => .toChild (.place .medium .s4) .fd2 (.L (.R (.R (.R (.L (.R (.R (.R (.R (.L .stop))))))))))
  | .slide .s4 .s8 => .toChild (.place .medium .s4) .fd2 (.L (.R (.R (.R (.L (.R (.R (.R (.L (.L .stop))))))))))
  | _ => .toChild (.place .medium .s8) .e (.L (.R (.R (.R (.L (.R (.L (.R (.L (.R .stop)))))))))))
private def w10 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.place .medium .s8) .e (.L (.R (.R (.R (.R (.L (.L (.L (.L (.L .stop))))))))))
  | .place .large .s5 => .oppWin (.place .medium .s7)
  | .place .large .s6 => .oppWin (.place .medium .s7)
  | .place .small .s6 => .oppWin (.place .medium .s7)
  | .place .small .s7 => .oppWin (.place .medium .s7)
  | .slide .s0 .s4 => .toChild (.place .medium .s0) .e (.L (.R (.R (.R (.R (.L (.L (.L (.L (.R .stop))))))))))
  | .slide .s0 .s5 => .oppWin (.place .medium .s7)
  | .slide .s0 .s6 => .oppWin (.place .medium .s7)
  | _ => .oppWin (.place .medium .s5))
private def w11 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.place .medium .s6) .e (.L (.R (.R (.R (.R (.L (.L (.L (.R (.L .stop))))))))))
  | .place .large .s5 => .oppWin (.place .medium .s7)
  | .place .small .s7 => .oppWin (.place .medium .s7)
  | .slide .s2 .s4 => .toChild (.place .medium .s0) .e (.L (.R (.R (.R (.R (.L (.L (.L (.L (.R .stop))))))))))
  | .slide .s2 .s5 => .oppWin (.place .medium .s7)
  | .slide .s2 .s6 => .oppWin (.place .medium .s7)
  | _ => .oppWin (.place .medium .s5))
private def w12 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.place .medium .s2) .e (.L (.R (.R (.R (.R (.L (.L (.L (.R (.R .stop))))))))))
  | .place .large .s7 => .toChild (.place .medium .s2) .r90 (.L (.R (.R (.R (.R (.L (.L (.R (.L (.L .stop))))))))))
  | .slide .s3 .s4 => .toChild (.place .medium .s2) .r270 (.L (.R (.R (.R (.R (.L (.L (.L (.L (.R .stop))))))))))
  | .slide .s3 .s7 => .oppWin (.place .medium .s3)
  | _ => .oppWin (.place .medium .s7))
private def w13 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .oppWin (.place .medium .s3)
  | .place .large .s4 => .toChild (.place .medium .s2) .e (.L (.R (.R (.R (.R (.L (.L (.R (.L (.R .stop))))))))))
  | .place .large .s7 => .oppWin (.place .medium .s3)
  | .place .small .s0 => .oppWin (.place .medium .s3)
  | .place .small .s3 => .oppWin (.place .medium .s3)
  | .slide .s6 .s0 => .oppWin (.place .medium .s3)
  | .slide .s6 .s4 => .toChild (.place .medium .s2) .r270 (.L (.R (.R (.R (.R (.L (.L (.L (.L (.R .stop))))))))))
  | .slide .s6 .s7 => .oppWin (.place .medium .s3)
  | _ => .oppWin (.place .medium .s7))
private def w14 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s5 => .oppWin (.slide .s2 .s7)
  | .slide .s0 .s8 => .oppWin (.place .small .s0)
  | .slide .s4 .s5 => .oppWin (.slide .s2 .s7)
  | .slide .s4 .s6 => .toChild (.place .small .s4) .e (.L (.R (.R (.R (.R (.L (.L (.R (.R (.L .stop))))))))))
  | .slide .s4 .s8 => .oppWin (.place .small .s4)
  | _ => .oppWin (.slide .s3 .s5))
private def w15 : Move → DefWitness Move D4 :=
  (fun
  | .place .small .s7 => .toChild (.slide .s6 .s7) .fv (.L (.R (.R (.R (.R (.L (.L (.R (.R (.R .stop))))))))))
  | .slide .s0 .s6 => .toChild (.slide .s8 .s2) .fv (.L (.R (.R (.R (.R (.L (.R (.L (.L (.L .stop))))))))))
  | .slide .s4 .s6 => .toChild (.place .small .s4) .fv (.L (.R (.R (.R (.R (.L (.R (.L (.L (.R .stop))))))))))
  | .slide .s4 .s7 => .toChild (.place .small .s4) .fv (.L (.R (.R (.R (.R (.L (.R (.L (.R (.L .stop))))))))))
  | .slide .s5 .s7 => .oppWin (.slide .s3 .s7)
  | _ => .oppWin (.place .small .s7))
private def s0 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.leaf { c0 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 } })
        (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { m := .p2 }, c6 := { l := .p1 }, c8 := { l := .p2 } }))
      (.node
        (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } })
        (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { m := .p2 } })))
    (.node
      (.node
        (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 } })
        (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p1 } }))
      (.node
        (.leaf { c0 := { s := .p1, m := .p2 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 } })
        (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 } }))))
  (.node
    (.node
      (.node
        (.leaf { c0 := { m := .p2 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1 } })
        (.leaf { c1 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } }))
      (.node
        (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 } })
        (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 } })))
    (.node
      (.node
        (.leaf { c1 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 } })
        (.leaf { c1 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p1 } }))
      (.node
        (.leaf { c0 := { l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1 }, c6 := { m := .p2 }, c8 := { m := .p2 } })
        (.leaf { c0 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1 }, c6 := { m := .p2 }, c8 := { l := .p2 } }))))
private def wt0 : BinTree (Move → DefWitness Move D4) :=
  (.node (.node (.node (.node (.leaf w0) (.leaf w1)) (.node (.leaf w2) (.leaf w3))) (.node (.node (.leaf w4) (.leaf w5)) (.node (.leaf w6) (.leaf w7)))) (.node (.node (.node (.leaf w8) (.leaf w9)) (.node (.leaf w10) (.leaf w11))) (.node (.node (.leaf w12) (.leaf w13)) (.node (.leaf w14) (.leaf w15)))))
private theorem s0_ok : s0.Forall (fun s => ¬ WinsIn gobbletGame 3 s) :=
  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer1.tree1 Layer1.tree1_ok s0 wt0 (by decide)

private def w16 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.place .small .s6) .e (.L (.R (.R (.R (.R (.L (.R (.L (.R (.R .stop))))))))))
  | .place .large .s5 => .toChild (.place .small .s6) .fh (.L (.R (.R (.R (.R (.L (.R (.R (.L (.L .stop))))))))))
  | .slide .s0 .s4 => .oppWin (.place .small .s6)
  | _ => .oppWin (.slide .s8 .s5))
private def w17 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s5 => .toChild (.slide .s8 .s0) .fh (.L (.L (.L (.L (.R (.R (.R (.L (.R .stop)))))))))
  | .slide .s0 .s8 => .toChild (.place .medium .s0) .r180 (.L (.R (.R (.R (.R (.L (.R (.R (.L (.R .stop))))))))))
  | .slide .s4 .s5 => .toChild (.slide .s8 .s4) .fh (.L (.L (.L (.L (.R (.R (.R (.R (.R .stop)))))))))
  | .slide .s4 .s8 => .toChild (.place .medium .s4) .fh (.L (.R (.R (.R (.R (.L (.R (.R (.R (.L .stop))))))))))
  | _ => .oppWin (.place .medium .s5))
private def w18 : Move → DefWitness Move D4 :=
  (fun
  | .place .small .s5 => .toChild (.place .medium .s6) .e (.L (.R (.R (.R (.R (.R (.L (.L (.L (.L .stop))))))))))
  | .place .small .s6 => .toChild (.place .medium .s6) .e (.L (.R (.R (.R (.R (.R (.L (.L (.L (.R .stop))))))))))
  | .place .small .s8 => .toChild (.place .medium .s8) .fh (.L (.R (.R (.R (.R (.R (.L (.L (.R (.L .stop))))))))))
  | .slide .s1 .s0 => .toChild (.place .medium .s8) .e (.L (.R (.R (.R (.R (.R (.L (.L (.R (.R .stop))))))))))
  | .slide .s1 .s5 => .toChild (.slide .s7 .s0) .fh (.L (.L (.L (.L (.R (.R (.R (.L (.R .stop)))))))))
  | .slide .s1 .s6 => .toChild (.slide .s7 .s0) .fd1 (.L (.L (.L (.R (.L (.L (.L (.R (.L .stop)))))))))
  | .slide .s1 .s7 => .toChild (.place .medium .s1) .r180 (.L (.R (.R (.L (.R (.R (.R (.L (.R (.R .stop))))))))))
  | .slide .s1 .s8 => .toChild (.place .medium .s0) .r180 (.L (.R (.R (.R (.R (.R (.L (.R (.L (.L .stop))))))))))
  | .slide .s4 .s0 => .toChild (.place .medium .s4) .e (.L (.R (.R (.R (.R (.R (.L (.R (.L (.R .stop))))))))))
  | .slide .s4 .s5 => .toChild (.slide .s7 .s4) .fh (.L (.L (.L (.L (.R (.R (.R (.R (.L .stop)))))))))
  | .slide .s4 .s6 => .toChild (.slide .s7 .s4) .fd1 (.L (.L (.L (.R (.L (.L (.L (.R (.R .stop)))))))))
  | .slide .s4 .s7 => .toChild (.place .medium .s4) .fd1 (.L (.R (.R (.R (.R (.R (.L (.R (.R (.L .stop))))))))))
  | .slide .s4 .s8 => .toChild (.place .medium .s4) .fh (.L (.R (.R (.R (.R (.R (.L (.R (.R (.R .stop))))))))))
  | _ => .toChild (.place .medium .s0) .e (.L (.R (.R (.R (.R (.L (.R (.R (.R (.R .stop)))))))))))
private def w19 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s3 .s1 => .oppWin (.place .medium .s8)
  | .slide .s3 .s2 => .toChild (.place .medium .s6) .fh (.L (.R (.R (.R (.R (.R (.R (.L (.L (.L .stop))))))))))
  | .slide .s4 .s1 => .oppWin (.place .medium .s8)
  | .slide .s4 .s2 => .toChild (.place .medium .s4) .e (.L (.R (.R (.R (.R (.R (.R (.L (.L (.R .stop))))))))))
  | _ => .oppWin (.place .medium .s1))
private def w20 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s2 .s0 => .toChild (.place .medium .s8) .fd1 (.L (.R (.R (.R (.R (.R (.R (.L (.L (.L .stop))))))))))
  | .slide .s2 .s3 => .oppWin (.place .medium .s2)
  | .slide .s4 .s0 => .toChild (.place .medium .s4) .e (.L (.R (.R (.R (.R (.R (.R (.L (.R (.L .stop))))))))))
  | .slide .s4 .s3 => .toChild (.slide .s0 .s4) .e (.L (.L (.L (.R (.L (.L (.L (.R (.R .stop)))))))))
  | _ => .oppWin (.place .medium .s3))
private def w21 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s7 => .oppWin (.place .medium .s2)
  | .slide .s0 .s8 => .toChild (.place .medium .s0) .r180 (.L (.R (.R (.R (.R (.R (.R (.L (.L (.L .stop))))))))))
  | .slide .s4 .s7 => .oppWin (.place .medium .s2)
  | .slide .s4 .s8 => .toChild (.place .medium .s4) .fv (.L (.R (.R (.R (.R (.R (.R (.L (.R (.R .stop))))))))))
  | _ => .oppWin (.place .medium .s7))
private def w22 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .medium .s8) .e (.L (.R (.R (.R (.R (.R (.R (.R (.L (.L .stop))))))))))
  | .place .large .s1 => .oppWin (.place .medium .s6)
  | .slide .s4 .s0 => .toChild (.place .medium .s4) .e (.L (.R (.R (.R (.R (.R (.R (.R (.L (.R .stop))))))))))
  | .slide .s4 .s1 => .oppWin (.place .medium .s6)
  | _ => .oppWin (.place .medium .s1))
private def w23 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .medium .s8) .e (.L (.R (.R (.R (.R (.R (.R (.R (.R (.L .stop))))))))))
  | .place .large .s1 => .toChild (.place .medium .s7) .e (.L (.R (.R (.R (.R (.R (.R (.R (.R (.R .stop))))))))))
  | .slide .s4 .s0 => .toChild (.place .medium .s4) .e (.R (.L (.L (.L (.L (.L (.L (.L (.L .stop)))))))))
  | .slide .s4 .s1 => .toChild (.place .medium .s4) .e (.R (.L (.L (.L (.L (.L (.L (.L (.R .stop)))))))))
  | _ => .oppWin (.place .medium .s0))
private def w24 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s5 => .toChild (.place .medium .s0) .fh (.R (.L (.L (.L (.L (.L (.L (.R (.L .stop)))))))))
  | .place .large .s8 => .toChild (.place .medium .s0) .r180 (.R (.L (.L (.L (.L (.L (.L (.R (.R .stop)))))))))
  | .slide .s4 .s5 => .toChild (.place .medium .s4) .fh (.R (.L (.L (.L (.L (.L (.R (.L (.L .stop)))))))))
  | .slide .s4 .s8 => .oppWin (.place .medium .s4)
  | _ => .oppWin (.place .medium .s8))
private def w25 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .medium .s8) .e (.R (.L (.L (.L (.L (.L (.R (.L (.R .stop)))))))))
  | .place .large .s6 => .toChild (.place .medium .s0) .fd1 (.R (.L (.L (.L (.L (.L (.R (.R (.L .stop)))))))))
  | .slide .s4 .s0 => .oppWin (.place .medium .s4)
  | .slide .s4 .s6 => .toChild (.place .medium .s4) .fd1 (.R (.L (.L (.L (.L (.L (.R (.R (.R .stop)))))))))
  | _ => .oppWin (.place .medium .s0))
private def w26 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .medium .s0) .e (.R (.L (.L (.L (.L (.R (.L (.L (.R .stop)))))))))
  | .place .large .s3 => .toChild (.place .medium .s2) .e (.R (.L (.L (.L (.L (.R (.L (.R (.L .stop)))))))))
  | .place .large .s5 => .toChild (.place .medium .s3) .fd2 (.R (.L (.L (.L (.L (.R (.L (.R (.R .stop)))))))))
  | .place .large .s7 => .toChild (.place .medium .s2) .fd2 (.R (.L (.L (.L (.L (.R (.R (.L (.L .stop)))))))))
  | .place .large .s8 => .toChild (.place .medium .s0) .fd2 (.R (.L (.L (.L (.L (.R (.R (.L (.R .stop)))))))))
  | .place .small .s0 => .toChild (.place .medium .s0) .e (.R (.L (.L (.L (.L (.R (.R (.R (.L .stop)))))))))
  | .place .small .s2 => .toChild (.place .medium .s2) .e (.R (.L (.L (.L (.L (.R (.R (.R (.R .stop)))))))))
  | .place .small .s3 => .toChild (.place .medium .s3) .e (.R (.L (.L (.L (.R (.L (.L (.L (.L .stop)))))))))
  | .place .small .s7 => .toChild (.place .medium .s2) .fd2 (.R (.L (.L (.L (.R (.L (.L (.L (.R .stop)))))))))
  | .place .small .s8 => .toChild (.place .medium .s8) .fd2 (.R (.L (.L (.L (.R (.L (.L (.R (.L .stop)))))))))
  | .slide .s4 .s0 => .toChild (.place .medium .s4) .e (.R (.L (.L (.L (.R (.L (.L (.R (.R .stop)))))))))
  | .slide .s4 .s2 => .toChild (.place .medium .s4) .e (.R (.L (.L (.L (.R (.L (.R (.L (.L .stop)))))))))
  | .slide .s4 .s3 => .toChild (.place .medium .s4) .e (.R (.L (.L (.L (.R (.L (.R (.L (.R .stop)))))))))
  | .slide .s4 .s5 => .toChild (.place .medium .s4) .fd2 (.R (.L (.L (.L (.R (.L (.R (.R (.L .stop)))))))))
  | .slide .s4 .s7 => .toChild (.place .medium .s4) .fd2 (.R (.L (.L (.L (.R (.L (.R (.R (.R .stop)))))))))
  | .slide .s4 .s8 => .toChild (.place .medium .s4) .fd2 (.R (.L (.L (.L (.R (.R (.L (.L (.L .stop)))))))))
  | _ => .toChild (.place .medium .s8) .e (.R (.L (.L (.L (.L (.R (.L (.L (.L .stop))))))))))
private def w27 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s3 => .toChild (.place .medium .s2) .e (.R (.L (.L (.L (.R (.R (.L (.L (.R .stop)))))))))
  | .place .large .s6 => .toChild (.place .medium .s2) .fv (.R (.L (.L (.L (.R (.R (.L (.R (.L .stop)))))))))
  | .slide .s4 .s3 => .toChild (.place .medium .s4) .e (.R (.L (.L (.L (.R (.R (.L (.R (.R .stop)))))))))
  | .slide .s4 .s6 => .toChild (.place .medium .s4) .fv (.R (.L (.L (.L (.R (.R (.R (.L (.L .stop)))))))))
  | _ => .oppWin (.place .medium .s3))
private def w28 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.place .medium .s8) .e (.R (.L (.L (.L (.R (.R (.R (.L (.R .stop)))))))))
  | .place .large .s5 => .oppWin (.place .medium .s6)
  | .slide .s0 .s4 => .toChild (.place .medium .s0) .e (.R (.L (.L (.L (.R (.R (.R (.R (.L .stop)))))))))
  | .slide .s0 .s5 => .oppWin (.place .medium .s6)
  | _ => .oppWin (.place .medium .s5))
private def w29 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.place .medium .s7) .e (.R (.L (.L (.L (.R (.R (.R (.R (.R .stop)))))))))
  | .place .large .s5 => .oppWin (.place .medium .s6)
  | .slide .s1 .s4 => .toChild (.place .medium .s0) .e (.R (.L (.L (.L (.R (.R (.R (.R (.L .stop)))))))))
  | .slide .s1 .s5 => .oppWin (.place .medium .s6)
  | _ => .oppWin (.place .medium .s5))
private def w30 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s3 => .oppWin (.place .medium .s2)
  | .place .large .s4 => .toChild (.place .medium .s7) .e (.R (.L (.L (.R (.L (.L (.L (.L (.L .stop)))))))))
  | .slide .s1 .s3 => .oppWin (.place .medium .s2)
  | .slide .s1 .s4 => .toChild (.place .medium .s8) .r180 (.R (.L (.L (.L (.R (.R (.R (.R (.L .stop)))))))))
  | _ => .oppWin (.place .medium .s3))
private def w31 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s3 => .oppWin (.place .medium .s2)
  | .place .large .s4 => .toChild (.place .medium .s8) .e (.R (.L (.L (.R (.L (.L (.L (.L (.R .stop)))))))))
  | .slide .s0 .s3 => .oppWin (.place .medium .s2)
  | .slide .s0 .s4 => .toChild (.place .medium .s8) .r180 (.R (.L (.L (.L (.R (.R (.R (.R (.L .stop)))))))))
  | _ => .oppWin (.place .medium .s3))
private def s1 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.leaf { c0 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c5 := { m := .p1 }, c8 := { l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } }))
      (.node
        (.leaf { c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } })
        (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 } })))
    (.node
      (.node
        (.leaf { c0 := { m := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { l := .p1 }, c6 := { m := .p1, l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } }))
      (.node
        (.leaf { c0 := { s := .p1, m := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 } })
        (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 } }))))
  (.node
    (.node
      (.node
        (.leaf { c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 } })
        (.leaf { c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { s := .p1, m := .p2 } }))
      (.node
        (.leaf { c1 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p1, l := .p2 } })
        (.leaf { c0 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } })))
    (.node
      (.node
        (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 } })
        (.leaf { c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 } }))
      (.node
        (.leaf { c1 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } }))))
private def wt1 : BinTree (Move → DefWitness Move D4) :=
  (.node (.node (.node (.node (.leaf w16) (.leaf w17)) (.node (.leaf w18) (.leaf w19))) (.node (.node (.leaf w20) (.leaf w21)) (.node (.leaf w22) (.leaf w23)))) (.node (.node (.node (.leaf w24) (.leaf w25)) (.node (.leaf w26) (.leaf w27))) (.node (.node (.leaf w28) (.leaf w29)) (.node (.leaf w30) (.leaf w31)))))
private theorem s1_ok : s1.Forall (fun s => ¬ WinsIn gobbletGame 3 s) :=
  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer1.tree1 Layer1.tree1_ok s1 wt1 (by decide)

private def w32 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s7 => .oppWin (.slide .s1 .s7)
  | .place .small .s7 => .oppWin (.slide .s1 .s7)
  | .slide .s0 .s7 => .oppWin (.place .small .s3)
  | .slide .s0 .s8 => .oppWin (.place .small .s3)
  | .slide .s4 .s7 => .toChild (.place .small .s4) .r90 (.R (.L (.L (.R (.L (.L (.L (.R (.L .stop)))))))))
  | .slide .s4 .s8 => .toChild (.slide .s6 .s4) .fh (.R (.L (.L (.R (.L (.L (.L (.R (.R .stop)))))))))
  | _ => .oppWin (.place .small .s7))
private def w33 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .oppWin (.slide .s6 .s7)
  | .place .large .s4 => .toChild (.slide .s6 .s8) .e (.R (.L (.L (.R (.L (.L (.R (.L (.L .stop)))))))))
  | .slide .s0 .s2 => .oppWin (.slide .s6 .s7)
  | .slide .s0 .s4 => .oppWin (.place .small .s2)
  | _ => .oppWin (.slide .s1 .s2))
private def w34 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s5 => .oppWin (.slide .s1 .s5)
  | .place .small .s5 => .oppWin (.slide .s1 .s5)
  | .slide .s0 .s2 => .toChild (.slide .s8 .s6) .fh (.R (.L (.L (.R (.L (.L (.R (.L (.R .stop)))))))))
  | .slide .s4 .s2 => .toChild (.place .small .s4) .e (.R (.L (.L (.R (.L (.L (.R (.R (.L .stop)))))))))
  | .slide .s4 .s5 => .toChild (.place .small .s4) .fh (.R (.L (.L (.R (.L (.L (.R (.R (.R .stop)))))))))
  | _ => .oppWin (.place .small .s5))
private def w35 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s7 => .oppWin (.slide .s6 .s5)
  | .slide .s0 .s8 => .oppWin (.place .small .s0)
  | .slide .s4 .s2 => .oppWin (.place .small .s7)
  | .slide .s4 .s7 => .oppWin (.slide .s6 .s5)
  | .slide .s4 .s8 => .oppWin (.place .small .s4)
  | _ => .oppWin (.slide .s1 .s7))
private def w36 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.place .small .s2) .e (.R (.L (.L (.R (.L (.R (.L (.L (.L .stop)))))))))
  | .place .large .s7 => .toChild (.place .small .s2) .r90 (.R (.L (.L (.R (.L (.R (.L (.L (.R .stop)))))))))
  | .slide .s0 .s4 => .oppWin (.place .small .s2)
  | _ => .oppWin (.slide .s8 .s7))
private def w37 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s7 => .oppWin (.slide .s1 .s7)
  | .place .small .s7 => .oppWin (.slide .s1 .s7)
  | .slide .s0 .s7 => .oppWin (.place .small .s0)
  | .slide .s0 .s8 => .oppWin (.place .small .s0)
  | .slide .s4 .s7 => .toChild (.place .small .s4) .r90 (.R (.L (.L (.R (.L (.R (.L (.R (.L .stop)))))))))
  | .slide .s4 .s8 => .toChild (.slide .s6 .s4) .fh (.R (.L (.L (.R (.L (.R (.L (.R (.R .stop)))))))))
  | _ => .oppWin (.place .small .s7))
private def w38 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s0 => .toChild (.slide .s2 .s0) .e (.R (.L (.L (.R (.L (.R (.R (.L (.L .stop)))))))))
  | .place .medium .s5 => .toChild (.place .small .s6) .e (.R (.L (.L (.R (.L (.R (.R (.L (.R .stop)))))))))
  | .place .medium .s6 => .toChild (.slide .s2 .s6) .fd1 (.R (.L (.L (.R (.L (.R (.R (.R (.L .stop)))))))))
  | .place .medium .s8 => .toChild (.slide .s2 .s8) .fh (.R (.L (.L (.L (.L (.R (.L (.R (.R .stop)))))))))
  | .place .small .s0 => .toChild (.slide .s2 .s0) .e (.R (.L (.L (.R (.L (.R (.R (.R (.R .stop)))))))))
  | .place .small .s5 => .toChild (.place .small .s6) .e (.R (.L (.L (.R (.R (.L (.L (.L (.L .stop)))))))))
  | .place .small .s6 => .toChild (.slide .s2 .s6) .fd1 (.R (.L (.L (.R (.R (.L (.L (.L (.R .stop)))))))))
  | .place .small .s8 => .toChild (.slide .s2 .s8) .fh (.R (.L (.L (.R (.R (.L (.L (.R (.L .stop)))))))))
  | .slide .s1 .s0 => .toChild (.slide .s2 .s8) .fd1 (.R (.L (.L (.R (.R (.L (.L (.R (.R .stop)))))))))
  | .slide .s4 .s0 => .toChild (.place .small .s4) .e (.R (.L (.L (.R (.R (.L (.R (.L (.L .stop)))))))))
  | .slide .s4 .s5 => .toChild (.place .small .s4) .fh (.R (.L (.L (.R (.R (.L (.R (.L (.R .stop)))))))))
  | .slide .s4 .s6 => .toChild (.place .small .s4) .fd1 (.R (.L (.L (.R (.R (.L (.R (.R (.L .stop)))))))))
  | .slide .s4 .s7 => .toChild (.slide .s3 .s4) .fd1 (.R (.L (.L (.R (.R (.L (.R (.R (.R .stop)))))))))
  | .slide .s4 .s8 => .toChild (.place .small .s4) .fh (.R (.L (.L (.R (.R (.R (.L (.L (.L .stop)))))))))
  | _ => .oppWin (.place .small .s0))
private def w39 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .oppWin (.slide .s6 .s7)
  | .place .large .s4 => .toChild (.slide .s6 .s8) .e (.R (.L (.L (.R (.R (.R (.L (.L (.R .stop)))))))))
  | .slide .s0 .s2 => .oppWin (.slide .s6 .s7)
  | .slide .s0 .s4 => .oppWin (.place .small .s0)
  | _ => .oppWin (.slide .s1 .s2))
private def w40 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.slide .s2 .s7) .e (.R (.L (.L (.R (.R (.R (.L (.R (.L .stop)))))))))
  | .place .large .s5 => .oppWin (.slide .s3 .s6)
  | .slide .s1 .s4 => .oppWin (.place .small .s0)
  | .slide .s1 .s5 => .oppWin (.slide .s3 .s6)
  | _ => .oppWin (.slide .s2 .s5))
private def w41 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s5 => .oppWin (.slide .s1 .s5)
  | .place .small .s5 => .oppWin (.slide .s1 .s5)
  | .slide .s0 .s2 => .toChild (.slide .s8 .s6) .e (.R (.L (.L (.R (.R (.R (.L (.R (.R .stop)))))))))
  | .slide .s0 .s5 => .oppWin (.place .small .s0)
  | .slide .s4 .s2 => .toChild (.place .small .s4) .e (.R (.L (.L (.R (.R (.R (.R (.L (.L .stop)))))))))
  | .slide .s4 .s5 => .toChild (.place .small .s4) .fh (.R (.L (.L (.R (.R (.R (.R (.L (.R .stop)))))))))
  | _ => .oppWin (.place .small .s5))
private def w42 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s7 => .oppWin (.slide .s8 .s0)
  | .place .small .s7 => .oppWin (.slide .s8 .s0)
  | .slide .s2 .s6 => .toChild (.slide .s8 .s2) .fd1 (.R (.L (.L (.R (.R (.R (.R (.R (.L .stop)))))))))
  | .slide .s2 .s7 => .oppWin (.slide .s8 .s0)
  | .slide .s4 .s6 => .toChild (.slide .s8 .s4) .e (.R (.L (.L (.R (.R (.R (.R (.R (.R .stop)))))))))
  | .slide .s4 .s7 => .oppWin (.slide .s8 .s0)
  | _ => .oppWin (.place .small .s7))
private def w43 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s6 => .oppWin (.slide .s3 .s6)
  | .place .small .s6 => .oppWin (.slide .s3 .s6)
  | .slide .s1 .s6 => .toChild (.slide .s8 .s2) .fd1 (.R (.L (.R (.L (.L (.L (.L (.L (.L (.L .stop))))))))))
  | .slide .s1 .s7 => .toChild (.place .small .s0) .r90 (.R (.L (.R (.L (.L (.L (.L (.L (.L (.R .stop))))))))))
  | .slide .s4 .s6 => .toChild (.place .small .s4) .fd1 (.R (.L (.R (.L (.L (.L (.L (.L (.R (.L .stop))))))))))
  | .slide .s4 .s7 => .toChild (.slide .s3 .s4) .fd1 (.R (.L (.R (.L (.L (.L (.L (.L (.R (.R .stop))))))))))
  | _ => .oppWin (.place .small .s6))
private def w44 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s3 .s0 => .oppWin (.slide .s6 .s8)
  | .slide .s3 .s2 => .toChild (.place .small .s0) .fh (.R (.L (.R (.L (.L (.L (.L (.R (.L (.L .stop))))))))))
  | .slide .s4 .s0 => .oppWin (.slide .s6 .s8)
  | .slide .s4 .s2 => .toChild (.place .small .s4) .e (.R (.L (.R (.L (.L (.L (.L (.R (.L (.R .stop))))))))))
  | _ => .oppWin (.slide .s6 .s0))
private def w45 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s2 .s0 => .oppWin (.place .small .s7)
  | .slide .s2 .s6 => .toChild (.slide .s8 .s2) .fd1 (.R (.L (.L (.R (.R (.R (.L (.R (.R .stop)))))))))
  | .slide .s4 .s0 => .oppWin (.place .small .s7)
  | .slide .s4 .s6 => .toChild (.slide .s8 .s4) .fd1 (.R (.L (.R (.L (.L (.L (.L (.R (.R (.L .stop))))))))))
  | _ => .oppWin (.slide .s8 .s0))
private def w46 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s3 .s2 => .toChild (.place .small .s8) .r270 (.R (.L (.R (.L (.L (.L (.L (.R (.L (.L .stop))))))))))
  | .slide .s3 .s8 => .oppWin (.slide .s6 .s0)
  | .slide .s4 .s2 => .toChild (.place .small .s4) .e (.R (.L (.R (.L (.L (.L (.L (.R (.R (.R .stop))))))))))
  | .slide .s4 .s8 => .oppWin (.slide .s6 .s0)
  | _ => .oppWin (.slide .s6 .s8))
private def w47 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .oppWin (.place .medium .s6)
  | .slide .s4 .s2 => .oppWin (.place .medium .s6)
  | _ => .oppWin (.place .medium .s2))
private def s2 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c8 := { m := .p2 } })
        (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c6 := { l := .p2 } }))
      (.node
        (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c8 := { m := .p2 } })))
    (.node
      (.node
        (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c8 := { l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c8 := { m := .p2 } }))
      (.node
        (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } })
        (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { m := .p2 }, c6 := { l := .p2 } }))))
  (.node
    (.node
      (.node
        (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 } })
        (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } }))
      (.node
        (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c6 := { m := .p2 }, c8 := { l := .p2 } })
        (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 }, c8 := { l := .p2 } })))
    (.node
      (.node
        (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 } })
        (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { m := .p2 }, c8 := { l := .p2 } }))
      (.node
        (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { m := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p2 } })
        (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 } }))))
private def wt2 : BinTree (Move → DefWitness Move D4) :=
  (.node (.node (.node (.node (.leaf w32) (.leaf w33)) (.node (.leaf w34) (.leaf w35))) (.node (.node (.leaf w36) (.leaf w37)) (.node (.leaf w38) (.leaf w39)))) (.node (.node (.node (.leaf w40) (.leaf w41)) (.node (.leaf w42) (.leaf w43))) (.node (.node (.leaf w44) (.leaf w45)) (.node (.leaf w46) (.leaf w47)))))
private theorem s2_ok : s2.Forall (fun s => ¬ WinsIn gobbletGame 3 s) :=
  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer1.tree1 Layer1.tree1_ok s2 wt2 (by decide)

private def w48 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .medium .s8) .e (.R (.L (.R (.L (.L (.L (.R (.L (.L (.L .stop))))))))))
  | .slide .s4 .s0 => .toChild (.place .medium .s4) .e (.R (.L (.R (.L (.L (.L (.R (.L (.L (.R .stop))))))))))
  | _ => .oppWin (.place .medium .s0))
private def w49 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .medium .s8) .e (.L (.R (.R (.R (.L (.L (.L (.L (.R (.R .stop))))))))))
  | .place .large .s2 => .toChild (.place .medium .s6) .e (.R (.L (.R (.L (.L (.L (.R (.L (.R (.L .stop))))))))))
  | .place .large .s5 => .toChild (.place .medium .s0) .fh (.R (.L (.R (.L (.L (.L (.R (.L (.R (.R .stop))))))))))
  | .place .large .s6 => .toChild (.place .medium .s2) .e (.R (.L (.R (.L (.L (.L (.R (.R (.L (.L .stop))))))))))
  | .place .large .s7 => .toChild (.place .medium .s0) .r90 (.R (.L (.R (.L (.L (.L (.R (.R (.L (.R .stop))))))))))
  | .place .large .s8 => .toChild (.place .medium .s0) .fh (.R (.L (.R (.L (.L (.L (.R (.R (.R (.L .stop))))))))))
  | .place .small .s0 => .toChild (.place .medium .s0) .e (.R (.L (.R (.L (.L (.L (.R (.R (.R (.R .stop))))))))))
  | .place .small .s2 => .toChild (.place .medium .s2) .e (.R (.L (.R (.L (.L (.R (.L (.L (.L (.L .stop))))))))))
  | .place .small .s6 => .toChild (.place .medium .s6) .e (.R (.L (.R (.L (.L (.R (.L (.L (.L (.R .stop))))))))))
  | .place .small .s7 => .toChild (.place .medium .s0) .e (.R (.L (.R (.L (.L (.R (.L (.L (.R (.L .stop))))))))))
  | .place .small .s8 => .toChild (.place .medium .s8) .fh (.R (.L (.R (.L (.L (.R (.L (.L (.R (.R .stop))))))))))
  | .slide .s4 .s5 => .toChild (.place .medium .s4) .fh (.R (.L (.R (.L (.L (.R (.L (.R (.L (.L .stop))))))))))
  | _ => .oppWin (.place .medium .s4))
private def w50 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.place .small .s8) .fh (.R (.L (.R (.L (.L (.R (.L (.R (.L (.R .stop))))))))))
  | .place .large .s8 => .oppWin (.slide .s6 .s0)
  | .slide .s4 .s2 => .toChild (.place .small .s4) .fh (.R (.L (.R (.L (.L (.R (.L (.R (.R (.L .stop))))))))))
  | .slide .s4 .s8 => .oppWin (.slide .s6 .s0)
  | _ => .oppWin (.slide .s6 .s8))
private def w51 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .small .s2) .e (.R (.L (.R (.L (.L (.R (.L (.R (.R (.R .stop))))))))))
  | .place .large .s2 => .oppWin (.slide .s8 .s6)
  | .slide .s4 .s0 => .toChild (.place .small .s4) .e (.R (.L (.R (.L (.L (.R (.R (.L (.L (.L .stop))))))))))
  | .slide .s4 .s2 => .oppWin (.slide .s8 .s6)
  | _ => .oppWin (.slide .s8 .s2))
private def w52 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .oppWin (.place .small .s5)
  | .place .large .s2 => .toChild (.slide .s8 .s6) .e (.R (.L (.R (.L (.L (.R (.R (.L (.L (.R .stop))))))))))
  | .slide .s4 .s0 => .oppWin (.place .small .s5)
  | .slide .s4 .s2 => .toChild (.place .small .s4) .e (.R (.L (.R (.L (.L (.R (.R (.L (.R (.L .stop))))))))))
  | _ => .oppWin (.slide .s8 .s0))
private def w53 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.slide .s6 .s8) .e (.R (.L (.R (.L (.L (.R (.R (.L (.R (.R .stop))))))))))
  | .place .large .s3 => .toChild (.place .small .s2) .e (.R (.L (.R (.L (.L (.R (.R (.R (.L (.L .stop))))))))))
  | .place .medium .s0 => .oppWin (.slide .s1 .s0)
  | .slide .s4 .s0 => .oppWin (.place .small .s4)
  | .slide .s4 .s3 => .toChild (.place .small .s4) .e (.R (.L (.R (.L (.L (.R (.R (.R (.L (.R .stop))))))))))
  | _ => .oppWin (.place .small .s0))
private def w54 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .toChild (.slide .s8 .s6) .e (.R (.L (.R (.L (.L (.R (.R (.R (.R (.L .stop))))))))))
  | .place .large .s5 => .oppWin (.slide .s8 .s0)
  | .slide .s4 .s2 => .toChild (.place .small .s4) .e (.R (.L (.R (.L (.L (.R (.R (.R (.R (.R .stop))))))))))
  | .slide .s4 .s5 => .oppWin (.slide .s8 .s0)
  | _ => .oppWin (.slide .s3 .s5))
private def w55 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.place .small .s6) .e (.R (.L (.R (.L (.R (.L (.L (.L (.L (.L .stop))))))))))
  | .place .large .s6 => .oppWin (.slide .s8 .s2)
  | .slide .s4 .s0 => .toChild (.place .small .s4) .e (.R (.L (.R (.L (.R (.L (.L (.L (.L (.R .stop))))))))))
  | .slide .s4 .s6 => .oppWin (.slide .s8 .s2)
  | _ => .oppWin (.slide .s8 .s6))
private def w56 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.place .small .s2) .e (.R (.L (.R (.L (.R (.L (.L (.L (.R (.L .stop))))))))))
  | .place .large .s7 => .oppWin (.slide .s8 .s5)
  | .slide .s0 .s4 => .toChild (.place .small .s0) .e (.R (.L (.R (.L (.R (.L (.L (.L (.R (.R .stop))))))))))
  | .slide .s0 .s7 => .oppWin (.slide .s8 .s5)
  | _ => .oppWin (.slide .s8 .s7))
private def w57 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .oppWin (.slide .s8 .s7)
  | .place .large .s4 => .toChild (.slide .s8 .s6) .e (.R (.L (.R (.L (.R (.L (.L (.R (.L (.L .stop))))))))))
  | .slide .s2 .s0 => .oppWin (.slide .s8 .s7)
  | .slide .s2 .s4 => .toChild (.place .small .s0) .e (.R (.L (.R (.L (.R (.L (.L (.L (.R (.R .stop))))))))))
  | _ => .oppWin (.slide .s1 .s0))
private def w58 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .oppWin (.slide .s8 .s5)
  | .place .large .s4 => .toChild (.slide .s8 .s7) .e (.R (.L (.L (.R (.R (.R (.L (.R (.L .stop)))))))))
  | .slide .s1 .s0 => .oppWin (.slide .s8 .s5)
  | .slide .s1 .s4 => .toChild (.place .small .s0) .fd1 (.R (.L (.R (.L (.R (.L (.L (.L (.R (.R .stop))))))))))
  | _ => .oppWin (.slide .s3 .s0))
private def w59 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .oppWin (.slide .s6 .s7)
  | .place .large .s4 => .toChild (.place .small .s2) .e (.R (.L (.R (.L (.R (.L (.L (.R (.L (.R .stop))))))))))
  | .slide .s3 .s2 => .oppWin (.slide .s6 .s7)
  | .slide .s3 .s4 => .toChild (.place .small .s2) .fh (.R (.L (.R (.L (.R (.L (.L (.L (.R (.R .stop))))))))))
  | _ => .oppWin (.slide .s1 .s2))
private def w60 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .oppWin (.slide .s8 .s5)
  | .place .large .s4 => .toChild (.slide .s8 .s6) .e (.R (.L (.R (.L (.R (.L (.L (.R (.R (.L .stop))))))))))
  | .slide .s2 .s0 => .oppWin (.slide .s8 .s5)
  | .slide .s2 .s4 => .toChild (.place .small .s0) .fd1 (.R (.L (.R (.L (.R (.L (.L (.L (.R (.R .stop))))))))))
  | _ => .oppWin (.slide .s3 .s0))
private def w61 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .oppWin (.slide .s5 .s7)
  | .place .large .s4 => .toChild (.place .small .s2) .e (.R (.L (.R (.L (.R (.L (.L (.R (.R (.R .stop))))))))))
  | .slide .s3 .s2 => .oppWin (.slide .s5 .s7)
  | .slide .s3 .s4 => .toChild (.place .small .s2) .r270 (.R (.L (.R (.L (.R (.L (.L (.L (.R (.R .stop))))))))))
  | _ => .oppWin (.slide .s5 .s2))
private def w62 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s3 .s2 => .oppWin (.place .small .s6)
  | .slide .s3 .s8 => .oppWin (.place .small .s1)
  | .slide .s4 .s2 => .toChild (.place .small .s4) .e (.R (.L (.R (.L (.R (.L (.R (.L (.L (.L .stop))))))))))
  | .slide .s4 .s8 => .oppWin (.place .small .s1)
  | _ => .oppWin (.slide .s0 .s8))
private def w63 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s2 .s0 => .oppWin (.slide .s3 .s7)
  | .slide .s2 .s6 => .oppWin (.place .small .s2)
  | .slide .s4 .s0 => .oppWin (.slide .s3 .s7)
  | .slide .s4 .s6 => .oppWin (.place .small .s4)
  | _ => .oppWin (.slide .s8 .s0))
private def s3 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 } })
        (.leaf { c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 } }))
      (.node
        (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { m := .p2 }, c3 := { m := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p2 } })
        (.leaf { c0 := { s := .p1, m := .p2 }, c1 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } })))
    (.node
      (.node
        (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } })
        (.leaf { c1 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 } }))
      (.node
        (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { s := .p1, m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } })
        (.leaf { c0 := { m := .p2 }, c1 := { s := .p1, m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1 }, c8 := { l := .p2 } }))))
  (.node
    (.node
      (.node
        (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { m := .p2 }, c8 := { l := .p2 } })
        (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { m := .p2 }, c8 := { l := .p2 } }))
      (.node
        (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c8 := { l := .p2 } })
        (.leaf { c1 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 } })))
    (.node
      (.node
        (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c8 := { l := .p2 } })
        (.leaf { c1 := { s := .p1, m := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p2 } }))
      (.node
        (.leaf { c0 := { l := .p2 }, c2 := { m := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 } })
        (.leaf { c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p2 }, c8 := { l := .p2 } }))))
private def wt3 : BinTree (Move → DefWitness Move D4) :=
  (.node (.node (.node (.node (.leaf w48) (.leaf w49)) (.node (.leaf w50) (.leaf w51))) (.node (.node (.leaf w52) (.leaf w53)) (.node (.leaf w54) (.leaf w55)))) (.node (.node (.node (.leaf w56) (.leaf w57)) (.node (.leaf w58) (.leaf w59))) (.node (.node (.leaf w60) (.leaf w61)) (.node (.leaf w62) (.leaf w63)))))
private theorem s3_ok : s3.Forall (fun s => ¬ WinsIn gobbletGame 3 s) :=
  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer1.tree1 Layer1.tree1_ok s3 wt3 (by decide)

private def w64 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.place .small .s2) .e (.R (.L (.R (.L (.R (.L (.R (.L (.L (.R .stop))))))))))
  | .place .large .s8 => .toChild (.place .small .s2) .fv (.R (.L (.R (.L (.R (.L (.R (.L (.R (.L .stop))))))))))
  | .slide .s3 .s4 => .oppWin (.place .small .s6)
  | _ => .oppWin (.slide .s5 .s8))
private def w65 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s2 .s0 => .oppWin (.place .small .s7)
  | .slide .s2 .s6 => .oppWin (.place .small .s5)
  | .slide .s4 .s0 => .oppWin (.place .small .s7)
  | .slide .s4 .s6 => .toChild (.slide .s8 .s4) .e (.R (.L (.R (.L (.R (.L (.R (.L (.R (.R .stop))))))))))
  | _ => .oppWin (.slide .s8 .s0))
private def w66 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s3 .s2 => .oppWin (.place .small .s7)
  | .slide .s3 .s8 => .oppWin (.place .small .s3)
  | .slide .s4 .s2 => .oppWin (.place .small .s7)
  | .slide .s4 .s8 => .toChild (.place .small .s4) .fv (.R (.L (.R (.L (.R (.L (.R (.R (.L (.L .stop))))))))))
  | _ => .oppWin (.slide .s6 .s2))
private def w67 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .oppWin (.slide .s8 .s5)
  | .place .large .s4 => .toChild (.slide .s8 .s6) .e (.R (.L (.R (.L (.R (.L (.R (.R (.L (.R .stop))))))))))
  | .slide .s2 .s0 => .oppWin (.slide .s8 .s5)
  | .slide .s2 .s4 => .oppWin (.place .small .s5)
  | _ => .oppWin (.slide .s3 .s0))
private def w68 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .oppWin (.slide .s5 .s8)
  | .place .large .s4 => .toChild (.place .small .s8) .e (.R (.L (.R (.L (.R (.L (.R (.R (.R (.L .stop))))))))))
  | .slide .s3 .s2 => .oppWin (.slide .s5 .s8)
  | .slide .s3 .s4 => .oppWin (.place .small .s3)
  | _ => .oppWin (.slide .s5 .s2))
private def w69 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s7 => .oppWin (.slide .s1 .s7)
  | .place .small .s7 => .oppWin (.slide .s1 .s7)
  | .slide .s0 .s7 => .toChild (.place .small .s0) .r90 (.L (.R (.R (.L (.R (.R (.L (.R (.L (.R .stop))))))))))
  | .slide .s0 .s8 => .toChild (.slide .s6 .s0) .r270 (.L (.R (.L (.R (.L (.R (.R (.L (.L .stop)))))))))
  | .slide .s4 .s7 => .oppWin (.place .small .s2)
  | _ => .oppWin (.place .small .s7))
private def w70 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.slide .s6 .s8) .e (.L (.R (.R (.L (.R (.R (.L (.R (.R (.L .stop))))))))))
  | .place .large .s2 => .oppWin (.place .small .s3)
  | .slide .s4 .s0 => .oppWin (.place .small .s2)
  | .slide .s4 .s2 => .oppWin (.place .small .s3)
  | _ => .oppWin (.slide .s6 .s2))
private def w71 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s5 => .oppWin (.slide .s1 .s5)
  | .place .small .s5 => .oppWin (.slide .s1 .s5)
  | .slide .s0 .s2 => .toChild (.slide .s8 .s6) .fh (.L (.R (.R (.L (.R (.R (.L (.R (.R (.L .stop))))))))))
  | .slide .s0 .s5 => .oppWin (.place .small .s0)
  | .slide .s4 .s2 => .oppWin (.place .small .s7)
  | .slide .s4 .s5 => .oppWin (.place .small .s7)
  | _ => .oppWin (.place .small .s5))
private def w72 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s2 .s4 => .oppWin (.place .small .s7)
  | .slide .s2 .s7 => .oppWin (.slide .s5 .s0)
  | .slide .s2 .s8 => .oppWin (.place .small .s2)
  | .slide .s3 .s7 => .oppWin (.slide .s5 .s0)
  | .slide .s3 .s8 => .oppWin (.place .small .s3)
  | _ => .oppWin (.slide .s5 .s7))
private def w73 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s0 => .toChild (.slide .s2 .s0) .e (.L (.R (.R (.L (.R (.L (.R (.L (.R (.R .stop))))))))))
  | .place .medium .s5 => .toChild (.place .small .s6) .e (.R (.L (.R (.L (.R (.L (.R (.R (.R (.R .stop))))))))))
  | .place .medium .s6 => .toChild (.slide .s2 .s6) .fd1 (.R (.L (.R (.L (.R (.R (.L (.L (.L (.L .stop))))))))))
  | .place .medium .s8 => .toChild (.slide .s2 .s8) .fh (.R (.L (.L (.R (.L (.L (.L (.L (.L .stop)))))))))
  | .place .small .s0 => .toChild (.slide .s2 .s0) .e (.R (.L (.R (.L (.R (.R (.L (.L (.L (.R .stop))))))))))
  | .place .small .s5 => .toChild (.place .small .s6) .e (.R (.L (.R (.L (.R (.R (.L (.L (.R (.L .stop))))))))))
  | .place .small .s6 => .toChild (.slide .s2 .s6) .fd1 (.R (.L (.R (.L (.R (.R (.L (.L (.R (.R .stop))))))))))
  | .place .small .s8 => .toChild (.slide .s2 .s8) .fh (.R (.L (.R (.L (.R (.R (.L (.R (.L (.L .stop))))))))))
  | .slide .s1 .s0 => .toChild (.slide .s2 .s8) .fd1 (.L (.L (.R (.R (.R (.L (.L (.R (.L (.L .stop))))))))))
  | .slide .s1 .s5 => .toChild (.place .small .s6) .r180 (.L (.L (.R (.R (.R (.L (.L (.R (.L (.R .stop))))))))))
  | .slide .s1 .s6 => .toChild (.slide .s7 .s1) .r90 (.L (.L (.R (.R (.R (.L (.L (.R (.L (.L .stop))))))))))
  | .slide .s1 .s7 => .toChild (.slide .s2 .s1) .fv (.L (.L (.R (.R (.R (.L (.L (.R (.R (.L .stop))))))))))
  | .slide .s1 .s8 => .toChild (.slide .s7 .s0) .fv (.L (.L (.R (.R (.R (.L (.L (.R (.R (.R .stop))))))))))
  | .slide .s4 .s6 => .oppWin (.place .small .s5)
  | _ => .oppWin (.place .small .s6))
private def w74 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s6 => .oppWin (.slide .s3 .s6)
  | .place .small .s6 => .oppWin (.slide .s3 .s6)
  | .slide .s1 .s6 => .toChild (.slide .s7 .s2) .r90 (.R (.L (.R (.L (.R (.R (.L (.R (.L (.R .stop))))))))))
  | .slide .s1 .s7 => .toChild (.slide .s8 .s1) .fv (.L (.L (.R (.R (.R (.L (.L (.R (.R (.L .stop))))))))))
  | .slide .s4 .s6 => .oppWin (.place .small .s5)
  | .slide .s4 .s7 => .oppWin (.place .small .s5)
  | _ => .oppWin (.place .small .s6))
private def w75 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s3 .s2 => .toChild (.slide .s0 .s6) .r270 (.L (.R (.R (.L (.R (.R (.L (.R (.R (.L .stop))))))))))
  | .slide .s3 .s8 => .oppWin (.place .small .s1)
  | .slide .s4 .s2 => .oppWin (.place .small .s8)
  | .slide .s4 .s8 => .oppWin (.place .small .s1)
  | _ => .oppWin (.slide .s0 .s8))
private def w76 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s2 .s0 => .oppWin (.place .small .s7)
  | .slide .s2 .s6 => .toChild (.slide .s8 .s2) .r90 (.L (.R (.R (.L (.R (.R (.L (.R (.R (.L .stop))))))))))
  | .slide .s4 .s0 => .oppWin (.place .small .s7)
  | .slide .s4 .s6 => .oppWin (.place .small .s0)
  | _ => .oppWin (.slide .s8 .s0))
private def w77 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s5 => .oppWin (.place .small .s7)
  | .slide .s0 .s8 => .oppWin (.place .small .s0)
  | .slide .s4 .s5 => .oppWin (.place .small .s7)
  | .slide .s4 .s8 => .oppWin (.place .small .s4)
  | _ => .oppWin (.slide .s6 .s5))
private def w78 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s5 => .oppWin (.place .small .s7)
  | .slide .s0 .s8 => .oppWin (.place .small .s1)
  | .slide .s4 .s5 => .oppWin (.place .small .s7)
  | .slide .s4 .s8 => .oppWin (.place .small .s4)
  | _ => .oppWin (.slide .s6 .s5))
private def w79 : Move → DefWitness Move D4 :=
  (fun
  | .place .small .s3 => .toChild (.place .medium .s3) .e (.R (.L (.R (.L (.R (.R (.L (.R (.R (.L .stop))))))))))
  | .place .small .s5 => .toChild (.place .medium .s5) .fh (.R (.L (.R (.L (.R (.R (.L (.R (.R (.L .stop))))))))))
  | .place .small .s6 => .toChild (.place .medium .s6) .e (.R (.L (.R (.L (.R (.R (.L (.R (.R (.R .stop))))))))))
  | .place .small .s8 => .toChild (.place .medium .s8) .fh (.R (.L (.R (.L (.R (.R (.L (.R (.R (.R .stop))))))))))
  | .slide .s4 .s3 => .toChild (.place .medium .s4) .e (.R (.L (.R (.L (.R (.R (.R (.L (.L (.L .stop))))))))))
  | .slide .s4 .s5 => .toChild (.place .medium .s4) .fh (.R (.L (.R (.L (.R (.R (.R (.L (.L (.L .stop))))))))))
  | .slide .s4 .s6 => .toChild (.place .medium .s4) .fd1 (.R (.L (.R (.L (.R (.R (.R (.L (.L (.R .stop))))))))))
  | .slide .s4 .s7 => .toChild (.place .medium .s4) .r270 (.R (.L (.R (.L (.R (.R (.R (.L (.R (.L .stop))))))))))
  | .slide .s4 .s8 => .toChild (.place .medium .s4) .r270 (.R (.L (.R (.L (.R (.R (.R (.L (.L (.R .stop))))))))))
  | _ => .oppWin (.place .medium .s1))
private def s4 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.leaf { c0 := { l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 } })
        (.leaf { c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { m := .p2 }, c8 := { l := .p2 } }))
      (.node
        (.leaf { c0 := { s := .p1, m := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p2 }, c8 := { m := .p2 } })
        (.leaf { c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c8 := { l := .p2 } })))
    (.node
      (.node
        (.leaf { c0 := { s := .p1, m := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { l := .p2 }, c8 := { m := .p2 } }))
      (.node
        (.leaf { c0 := { m := .p2 }, c1 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { l := .p2 } }))))
  (.node
    (.node
      (.node
        (.leaf { c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p2 }, c8 := { m := .p2 } })
        (.leaf { c1 := { l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c7 := { m := .p2 } }))
      (.node
        (.leaf { c1 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c7 := { m := .p2 }, c8 := { l := .p2 } })
        (.leaf { c0 := { l := .p2 }, c2 := { m := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p1, l := .p2 } })))
    (.node
      (.node
        (.leaf { c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { m := .p2 }, c8 := { l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c8 := { m := .p2 } }))
      (.node
        (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c8 := { m := .p2 } })
        (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } }))))
private def wt4 : BinTree (Move → DefWitness Move D4) :=
  (.node (.node (.node (.node (.leaf w64) (.leaf w65)) (.node (.leaf w66) (.leaf w67))) (.node (.node (.leaf w68) (.leaf w69)) (.node (.leaf w70) (.leaf w71)))) (.node (.node (.node (.leaf w72) (.leaf w73)) (.node (.leaf w74) (.leaf w75))) (.node (.node (.leaf w76) (.leaf w77)) (.node (.leaf w78) (.leaf w79)))))
private theorem s4_ok : s4.Forall (fun s => ¬ WinsIn gobbletGame 3 s) :=
  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer1.tree1 Layer1.tree1_ok s4 wt4 (by decide)

private def w80 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s6 => .oppWin (.slide .s0 .s6)
  | .place .small .s6 => .oppWin (.slide .s0 .s6)
  | .slide .s1 .s6 => .oppWin (.place .small .s2)
  | .slide .s1 .s7 => .oppWin (.place .small .s2)
  | .slide .s4 .s6 => .oppWin (.place .small .s4)
  | .slide .s4 .s7 => .oppWin (.place .small .s4)
  | _ => .oppWin (.place .small .s6))
private def w81 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s5 => .oppWin (.slide .s2 .s7)
  | .slide .s0 .s8 => .oppWin (.place .small .s0)
  | .slide .s4 .s5 => .oppWin (.slide .s2 .s7)
  | .slide .s4 .s8 => .oppWin (.place .small .s4)
  | _ => .oppWin (.slide .s6 .s5))
private def w82 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s5 => .oppWin (.place .small .s7)
  | .slide .s0 .s8 => .oppWin (.place .small .s1)
  | .slide .s4 .s5 => .oppWin (.place .small .s7)
  | .slide .s4 .s8 => .oppWin (.place .small .s4)
  | _ => .oppWin (.slide .s6 .s5))
private def w83 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s5 => .oppWin (.place .small .s7)
  | .slide .s0 .s8 => .oppWin (.place .small .s0)
  | .slide .s4 .s5 => .oppWin (.place .small .s7)
  | .slide .s4 .s8 => .oppWin (.place .small .s4)
  | _ => .oppWin (.slide .s6 .s5))
private def w84 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s3 .s5 => .oppWin (.place .small .s0)
  | .slide .s3 .s8 => .oppWin (.place .small .s0)
  | .slide .s4 .s5 => .oppWin (.place .small .s4)
  | .slide .s4 .s8 => .oppWin (.place .small .s4)
  | _ => .oppWin (.slide .s6 .s8))
private def w85 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s5 => .toChild (.slide .s2 .s5) .fh (.L (.R (.R (.R (.R (.R (.R (.R (.R (.R .stop))))))))))
  | .place .medium .s6 => .toChild (.place .small .s8) .fd1 (.R (.L (.R (.L (.R (.R (.R (.L (.R (.R .stop))))))))))
  | .place .medium .s8 => .toChild (.place .small .s6) .fh (.R (.L (.R (.L (.R (.R (.R (.R (.L (.L .stop))))))))))
  | .place .small .s3 => .toChild (.slide .s2 .s3) .e (.R (.L (.R (.L (.R (.R (.R (.R (.L (.R .stop))))))))))
  | .place .small .s5 => .toChild (.slide .s2 .s3) .fh (.R (.L (.R (.L (.R (.R (.R (.R (.R (.L .stop))))))))))
  | .place .small .s6 => .toChild (.place .small .s8) .fd1 (.R (.L (.R (.L (.R (.R (.R (.R (.R (.R .stop))))))))))
  | .place .small .s8 => .toChild (.place .small .s6) .fh (.R (.L (.R (.R (.L (.L (.L (.L (.L (.L .stop))))))))))
  | .slide .s4 .s3 => .toChild (.place .small .s4) .e (.R (.L (.R (.R (.L (.L (.L (.L (.L (.R .stop))))))))))
  | .slide .s4 .s5 => .toChild (.place .small .s4) .fh (.R (.L (.R (.R (.L (.L (.L (.L (.R (.L .stop))))))))))
  | .slide .s4 .s6 => .toChild (.place .small .s4) .fd1 (.R (.L (.R (.R (.L (.L (.L (.L (.R (.R .stop))))))))))
  | .slide .s4 .s7 => .toChild (.slide .s2 .s4) .fd1 (.R (.L (.R (.R (.L (.L (.L (.R (.L (.L .stop))))))))))
  | .slide .s4 .s8 => .toChild (.place .small .s4) .r270 (.R (.L (.R (.R (.L (.L (.L (.R (.L (.R .stop))))))))))
  | _ => .toChild (.slide .s2 .s3) .e (.R (.L (.L (.R (.L (.R (.R (.L (.L .stop))))))))))
private def w86 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s6 => .toChild (.slide .s0 .s6) .fd1 (.R (.L (.L (.R (.L (.R (.R (.R (.L .stop)))))))))
  | .place .small .s6 => .oppWin (.slide .s7 .s6)
  | .slide .s1 .s6 => .oppWin (.place .small .s2)
  | .slide .s4 .s6 => .toChild (.place .small .s4) .fd1 (.R (.L (.R (.R (.L (.L (.L (.R (.R (.L .stop))))))))))
  | _ => .oppWin (.place .small .s6))
private def w87 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s1 => .oppWin (.slide .s0 .s8)
  | .place .small .s1 => .oppWin (.slide .s0 .s8)
  | .slide .s3 .s1 => .oppWin (.slide .s0 .s8)
  | .slide .s4 .s1 => .oppWin (.slide .s0 .s8)
  | _ => .oppWin (.place .small .s1))
private def w88 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s5 => .toChild (.slide .s2 .s3) .fh (.R (.L (.R (.R (.L (.L (.L (.R (.R (.R .stop))))))))))
  | .place .medium .s6 => .toChild (.place .small .s8) .fd1 (.R (.L (.R (.R (.L (.L (.R (.L (.L (.L .stop))))))))))
  | .place .medium .s8 => .toChild (.place .small .s6) .r270 (.R (.L (.R (.R (.L (.L (.R (.L (.L (.R .stop))))))))))
  | .slide .s4 .s3 => .toChild (.place .small .s4) .e (.R (.L (.R (.R (.L (.L (.R (.L (.R (.L .stop))))))))))
  | .slide .s4 .s5 => .toChild (.place .small .s4) .fh (.R (.L (.R (.R (.L (.L (.R (.L (.R (.R .stop))))))))))
  | .slide .s4 .s6 => .toChild (.place .small .s4) .fd1 (.R (.L (.R (.R (.L (.L (.R (.R (.L (.L .stop))))))))))
  | .slide .s4 .s7 => .toChild (.slide .s2 .s4) .fd1 (.R (.L (.R (.R (.L (.L (.R (.R (.L (.R .stop))))))))))
  | .slide .s4 .s8 => .toChild (.place .small .s4) .r270 (.R (.L (.R (.R (.L (.L (.R (.R (.R (.L .stop))))))))))
  | _ => .toChild (.slide .s2 .s3) .e (.R (.L (.L (.R (.L (.R (.R (.R (.R .stop))))))))))
private def w89 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s6 => .toChild (.slide .s0 .s6) .fd1 (.R (.L (.R (.R (.L (.L (.R (.R (.R (.R .stop))))))))))
  | .slide .s1 .s6 => .oppWin (.place .small .s2)
  | .slide .s4 .s6 => .toChild (.place .small .s4) .fd1 (.R (.L (.R (.R (.L (.R (.L (.L (.L (.L .stop))))))))))
  | _ => .oppWin (.place .small .s6))
private def w90 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s8 => .toChild (.slide .s2 .s8) .fh (.R (.L (.R (.R (.L (.R (.L (.L (.L (.R .stop))))))))))
  | .slide .s1 .s8 => .oppWin (.place .small .s0)
  | .slide .s3 .s8 => .oppWin (.slide .s7 .s8)
  | .slide .s4 .s8 => .toChild (.place .small .s4) .fh (.R (.L (.R (.R (.L (.R (.L (.L (.R (.L .stop))))))))))
  | _ => .oppWin (.place .small .s8))
private def w91 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s1 => .oppWin (.slide .s0 .s8)
  | .slide .s3 .s1 => .oppWin (.slide .s0 .s8)
  | .slide .s4 .s1 => .oppWin (.slide .s0 .s8)
  | _ => .oppWin (.place .small .s1))
private def w92 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s3 .s5 => .oppWin (.place .small .s0)
  | .slide .s3 .s8 => .oppWin (.place .small .s0)
  | .slide .s4 .s5 => .oppWin (.place .small .s4)
  | .slide .s4 .s8 => .oppWin (.place .small .s4)
  | _ => .oppWin (.slide .s6 .s8))
private def w93 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s5 => .oppWin (.slide .s2 .s6)
  | .place .small .s5 => .oppWin (.slide .s2 .s6)
  | .slide .s0 .s5 => .oppWin (.slide .s2 .s6)
  | .slide .s4 .s5 => .oppWin (.slide .s2 .s6)
  | _ => .oppWin (.place .small .s5))
private def w94 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s6 => .toChild (.slide .s4 .s6) .fd1 (.R (.L (.R (.R (.L (.R (.L (.L (.R (.R .stop))))))))))
  | .place .small .s6 => .oppWin (.slide .s7 .s6)
  | .slide .s0 .s6 => .toChild (.place .small .s8) .fd1 (.R (.L (.R (.R (.L (.R (.L (.R (.L (.L .stop))))))))))
  | _ => .oppWin (.place .small .s6))
private def w95 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s8 => .toChild (.place .small .s6) .fh (.R (.L (.R (.R (.L (.R (.L (.R (.L (.R .stop))))))))))
  | .place .small .s8 => .oppWin (.slide .s7 .s8)
  | .slide .s3 .s8 => .toChild (.place .small .s6) .r270 (.R (.L (.R (.R (.L (.R (.L (.R (.L (.L .stop))))))))))
  | _ => .oppWin (.place .small .s8))
private def s5 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c7 := { m := .p2 }, c8 := { l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c8 := { m := .p2 } }))
      (.node
        (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c8 := { m := .p2 } })
        (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c8 := { m := .p2 } })))
    (.node
      (.node
        (.leaf { c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
        (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } }))
      (.node
        (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } })
        (.leaf { c0 := { l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 } }))))
  (.node
    (.node
      (.node
        (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } })
        (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c3 := { s := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } }))
      (.node
        (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { s := .p1 }, c4 := { l := .p1 }, c5 := { l := .p2 }, c7 := { m := .p2 } })
        (.leaf { c0 := { l := .p2 }, c2 := { s := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 } })))
    (.node
      (.node
        (.leaf { c2 := { s := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2 }, c2 := { l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 }, c8 := { l := .p2 } }))
      (.node
        (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p2 }, c7 := { m := .p2 } })
        (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c7 := { m := .p2 } }))))
private def wt5 : BinTree (Move → DefWitness Move D4) :=
  (.node (.node (.node (.node (.leaf w80) (.leaf w81)) (.node (.leaf w82) (.leaf w83))) (.node (.node (.leaf w84) (.leaf w85)) (.node (.leaf w86) (.leaf w87)))) (.node (.node (.node (.leaf w88) (.leaf w89)) (.node (.leaf w90) (.leaf w91))) (.node (.node (.leaf w92) (.leaf w93)) (.node (.leaf w94) (.leaf w95)))))
private theorem s5_ok : s5.Forall (fun s => ¬ WinsIn gobbletGame 3 s) :=
  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer1.tree1 Layer1.tree1_ok s5 wt5 (by decide)

private def w96 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s6 => .toChild (.slide .s2 .s6) .fd1 (.R (.L (.R (.R (.L (.R (.L (.R (.R (.L .stop))))))))))
  | .place .small .s6 => .oppWin (.slide .s7 .s6)
  | .slide .s3 .s6 => .toChild (.place .small .s8) .fd1 (.R (.L (.R (.R (.L (.R (.L (.R (.L (.L .stop))))))))))
  | _ => .oppWin (.place .small .s6))
private def w97 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s8 => .toChild (.place .small .s6) .fh (.R (.L (.R (.R (.L (.R (.L (.R (.R (.R .stop))))))))))
  | .place .small .s8 => .oppWin (.slide .s5 .s8)
  | .slide .s2 .s8 => .toChild (.place .small .s2) .fv (.R (.L (.R (.R (.L (.R (.L (.R (.L (.L .stop))))))))))
  | _ => .oppWin (.place .small .s8))
private def w98 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s8 => .toChild (.slide .s0 .s8) .fv (.R (.L (.R (.R (.L (.R (.R (.L (.L (.L .stop))))))))))
  | .place .small .s8 => .toChild (.slide .s0 .s8) .fv (.R (.L (.R (.R (.L (.R (.R (.L (.L (.R .stop))))))))))
  | .slide .s3 .s8 => .oppWin (.place .small .s6)
  | .slide .s5 .s8 => .toChild (.place .small .s2) .fv (.R (.L (.R (.R (.L (.R (.L (.R (.L (.L .stop))))))))))
  | _ => .oppWin (.place .small .s8))
private def w99 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s0 => .toChild (.slide .s6 .s0) .e (.R (.L (.R (.R (.L (.R (.R (.L (.R (.L .stop))))))))))
  | .place .medium .s1 => .toChild (.slide .s6 .s1) .e (.R (.L (.R (.R (.L (.R (.R (.L (.R (.R .stop))))))))))
  | .place .medium .s7 => .toChild (.place .small .s8) .fd1 (.R (.L (.R (.R (.L (.R (.R (.R (.L (.L .stop))))))))))
  | .place .medium .s8 => .toChild (.place .small .s0) .fh (.R (.L (.R (.R (.L (.R (.R (.R (.L (.R .stop))))))))))
  | .place .small .s0 => .toChild (.slide .s5 .s0) .e (.R (.L (.R (.R (.L (.R (.R (.R (.R (.L .stop))))))))))
  | .place .small .s1 => .toChild (.slide .s6 .s1) .e (.R (.L (.R (.R (.L (.R (.R (.R (.R (.R .stop))))))))))
  | .place .small .s7 => .toChild (.place .small .s8) .fd1 (.R (.L (.R (.R (.R (.L (.L (.L (.L (.L .stop))))))))))
  | .place .small .s8 => .toChild (.place .small .s0) .fh (.R (.L (.R (.R (.R (.L (.L (.L (.L (.R .stop))))))))))
  | .slide .s3 .s5 => .oppWin (.place .small .s0)
  | _ => .oppWin (.place .small .s2))
private def w100 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s8 => .oppWin (.slide .s0 .s7)
  | .place .small .s8 => .oppWin (.slide .s0 .s7)
  | .slide .s2 .s8 => .oppWin (.slide .s0 .s7)
  | .slide .s3 .s8 => .oppWin (.slide .s0 .s7)
  | _ => .oppWin (.place .small .s8))
private def w101 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s8 => .oppWin (.slide .s0 .s7)
  | .place .small .s8 => .oppWin (.slide .s0 .s7)
  | .slide .s2 .s8 => .oppWin (.slide .s0 .s7)
  | .slide .s6 .s8 => .oppWin (.slide .s0 .s7)
  | _ => .oppWin (.place .small .s8))
private def w102 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s8 => .toChild (.slide .s0 .s8) .fh (.R (.L (.R (.R (.R (.L (.L (.L (.R (.L .stop))))))))))
  | .place .small .s8 => .oppWin (.slide .s6 .s8)
  | .slide .s3 .s8 => .oppWin (.place .small .s3)
  | _ => .oppWin (.place .small .s8))
private def w103 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s8 => .toChild (.slide .s0 .s8) .fd2 (.R (.L (.R (.R (.R (.L (.L (.L (.R (.R .stop))))))))))
  | .place .small .s8 => .toChild (.slide .s0 .s8) .fd2 (.R (.L (.R (.R (.R (.L (.L (.R (.L (.L .stop))))))))))
  | .slide .s2 .s8 => .oppWin (.place .small .s1)
  | .slide .s6 .s8 => .oppWin (.place .small .s3)
  | _ => .oppWin (.place .small .s8))
private def w104 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s1 => .oppWin (.slide .s0 .s8)
  | .place .small .s1 => .oppWin (.slide .s0 .s8)
  | .slide .s3 .s1 => .oppWin (.slide .s0 .s8)
  | .slide .s4 .s1 => .oppWin (.slide .s0 .s8)
  | _ => .oppWin (.place .small .s1))
private def w105 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s7 => .oppWin (.slide .s8 .s0)
  | .place .small .s7 => .oppWin (.slide .s8 .s0)
  | .slide .s2 .s7 => .oppWin (.slide .s8 .s0)
  | .slide .s4 .s7 => .oppWin (.slide .s8 .s0)
  | _ => .oppWin (.place .small .s7))
private def w106 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s8 => .toChild (.slide .s0 .s8) .fh (.R (.L (.R (.R (.R (.L (.L (.R (.L (.R .stop))))))))))
  | .place .small .s8 => .oppWin (.slide .s5 .s8)
  | .slide .s2 .s8 => .oppWin (.place .small .s2)
  | .slide .s3 .s8 => .oppWin (.place .small .s3)
  | _ => .oppWin (.place .small .s8))
private def w107 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s0 => .oppWin (.slide .s8 .s7)
  | .place .small .s0 => .oppWin (.slide .s8 .s7)
  | .slide .s2 .s0 => .oppWin (.slide .s8 .s7)
  | .slide .s6 .s0 => .oppWin (.slide .s8 .s7)
  | _ => .oppWin (.place .small .s0))
private def w108 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s1 => .oppWin (.slide .s0 .s8)
  | .place .small .s1 => .oppWin (.slide .s0 .s8)
  | .slide .s3 .s1 => .oppWin (.slide .s0 .s8)
  | .slide .s4 .s1 => .oppWin (.slide .s0 .s8)
  | _ => .oppWin (.place .small .s1))
private def w109 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s7 => .oppWin (.slide .s8 .s0)
  | .place .small .s7 => .oppWin (.slide .s8 .s0)
  | .slide .s2 .s7 => .oppWin (.slide .s8 .s0)
  | .slide .s4 .s7 => .oppWin (.slide .s8 .s0)
  | _ => .oppWin (.place .small .s7))
private def w110 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s6 => .toChild (.slide .s2 .s6) .fv (.R (.L (.R (.R (.L (.L (.L (.R (.L (.L .stop))))))))))
  | .place .small .s6 => .toChild (.slide .s2 .s6) .fv (.R (.L (.R (.R (.L (.L (.R (.R (.L (.R .stop))))))))))
  | .slide .s3 .s6 => .toChild (.place .small .s0) .r180 (.R (.L (.R (.R (.R (.L (.L (.R (.R (.L .stop))))))))))
  | .slide .s5 .s6 => .oppWin (.place .small .s8)
  | _ => .oppWin (.place .small .s6))
private def w111 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s0 => .toChild (.slide .s8 .s0) .e (.R (.L (.R (.R (.L (.R (.R (.L (.R (.L .stop))))))))))
  | .place .small .s0 => .oppWin (.slide .s5 .s0)
  | .slide .s2 .s0 => .oppWin (.place .small .s2)
  | _ => .oppWin (.place .small .s0))
private def s6 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c7 := { m := .p2 } })
        (.leaf { c0 := { l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 } }))
      (.node
        (.leaf { c0 := { l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 } })
        (.leaf { c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } })))
    (.node
      (.node
        (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2 } })
        (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } }))
      (.node
        (.leaf { c0 := { l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2 } })
        (.leaf { c0 := { l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } }))))
  (.node
    (.node
      (.node
        (.leaf { c0 := { l := .p2 }, c2 := { l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p2 } })
        (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c8 := { l := .p2 } }))
      (.node
        (.leaf { c0 := { l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p2 } })
        (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 }, c8 := { l := .p2 } })))
    (.node
      (.node
        (.leaf { c0 := { l := .p2 }, c2 := { l := .p2 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 } })
        (.leaf { c2 := { l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 }, c8 := { l := .p2 } }))
      (.node
        (.leaf { c2 := { l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 } })
        (.leaf { c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 }, c8 := { l := .p2 } }))))
private def wt6 : BinTree (Move → DefWitness Move D4) :=
  (.node (.node (.node (.node (.leaf w96) (.leaf w97)) (.node (.leaf w98) (.leaf w99))) (.node (.node (.leaf w100) (.leaf w101)) (.node (.leaf w102) (.leaf w103)))) (.node (.node (.node (.leaf w104) (.leaf w105)) (.node (.leaf w106) (.leaf w107))) (.node (.node (.leaf w108) (.leaf w109)) (.node (.leaf w110) (.leaf w111)))))
private theorem s6_ok : s6.Forall (fun s => ¬ WinsIn gobbletGame 3 s) :=
  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer1.tree1 Layer1.tree1_ok s6 wt6 (by decide)

private def w112 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s7 => .toChild (.slide .s6 .s7) .r90 (.R (.L (.R (.R (.R (.L (.L (.R (.R (.R .stop))))))))))
  | .place .small .s7 => .oppWin (.slide .s1 .s7)
  | .slide .s0 .s7 => .oppWin (.place .small .s3)
  | .slide .s4 .s7 => .toChild (.place .small .s4) .r90 (.R (.L (.R (.R (.R (.L (.R (.L (.L (.L .stop))))))))))
  | _ => .oppWin (.place .small .s7))
private def w113 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s1 => .oppWin (.place .small .s3)
  | .slide .s0 .s7 => .oppWin (.place .small .s3)
  | .slide .s2 .s1 => .oppWin (.place .small .s2)
  | .slide .s2 .s7 => .oppWin (.place .small .s2)
  | _ => .oppWin (.slide .s6 .s7))
private def w114 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s2 .s1 => .oppWin (.slide .s6 .s8)
  | .slide .s2 .s7 => .oppWin (.slide .s6 .s8)
  | .slide .s3 .s1 => .oppWin (.slide .s6 .s8)
  | .slide .s3 .s7 => .oppWin (.slide .s6 .s8)
  | _ => .oppWin (.slide .s6 .s7))
private def w115 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s8 => .oppWin (.slide .s5 .s0)
  | .slide .s3 .s8 => .oppWin (.slide .s5 .s0)
  | .slide .s4 .s8 => .oppWin (.slide .s5 .s0)
  | _ => .oppWin (.place .medium .s8))
private def w116 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s7 => .oppWin (.place .small .s0)
  | .slide .s0 .s8 => .oppWin (.place .small .s0)
  | .slide .s4 .s7 => .toChild (.place .small .s4) .r90 (.R (.L (.R (.R (.R (.L (.R (.L (.L (.R .stop))))))))))
  | .slide .s4 .s8 => .toChild (.slide .s6 .s4) .fh (.R (.L (.R (.R (.R (.L (.R (.L (.R (.L .stop))))))))))
  | _ => .oppWin (.slide .s3 .s7))
private def w117 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s2 .s0 => .oppWin (.slide .s5 .s7)
  | .slide .s2 .s4 => .oppWin (.place .small .s2)
  | .slide .s3 .s0 => .oppWin (.slide .s5 .s7)
  | .slide .s3 .s4 => .toChild (.slide .s5 .s6) .fh (.R (.L (.R (.R (.R (.L (.R (.L (.R (.R .stop))))))))))
  | _ => .oppWin (.slide .s5 .s0))
private def w118 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s5 => .oppWin (.slide .s1 .s5)
  | .place .small .s5 => .oppWin (.slide .s1 .s5)
  | .slide .s0 .s5 => .oppWin (.place .small .s0)
  | .slide .s0 .s8 => .oppWin (.place .small .s0)
  | .slide .s4 .s5 => .toChild (.place .small .s4) .fh (.R (.L (.R (.R (.R (.L (.R (.R (.L (.L .stop))))))))))
  | .slide .s4 .s8 => .toChild (.slide .s2 .s4) .fh (.R (.L (.L (.R (.L (.R (.L (.R (.R .stop)))))))))
  | _ => .oppWin (.place .small .s5))
private def w119 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.slide .s2 .s8) .e (.R (.L (.L (.R (.R (.R (.L (.L (.R .stop)))))))))
  | .place .large .s6 => .oppWin (.slide .s2 .s7)
  | .slide .s0 .s4 => .oppWin (.place .small .s0)
  | .slide .s0 .s6 => .oppWin (.slide .s2 .s7)
  | _ => .oppWin (.slide .s1 .s6))
private def w120 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s5 => .oppWin (.place .small .s7)
  | .slide .s0 .s7 => .oppWin (.slide .s3 .s2)
  | .slide .s0 .s8 => .oppWin (.place .small .s0)
  | .slide .s4 .s7 => .oppWin (.slide .s3 .s2)
  | .slide .s4 .s8 => .oppWin (.place .small .s4)
  | _ => .oppWin (.slide .s3 .s7))
private def w121 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s6 => .toChild (.place .medium .s2) .fv (.R (.L (.R (.R (.R (.L (.R (.R (.L (.R .stop))))))))))
  | .slide .s4 .s6 => .oppWin (.place .medium .s4)
  | _ => .oppWin (.place .medium .s6))
private def w122 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s6 => .oppWin (.slide .s0 .s6)
  | .slide .s1 .s6 => .oppWin (.place .small .s2)
  | .slide .s1 .s7 => .oppWin (.place .small .s2)
  | .slide .s4 .s6 => .oppWin (.place .small .s4)
  | .slide .s4 .s7 => .oppWin (.place .small .s4)
  | _ => .oppWin (.place .small .s6))
private def w123 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s5 => .oppWin (.place .small .s7)
  | .slide .s0 .s8 => .oppWin (.place .small .s0)
  | .slide .s4 .s5 => .oppWin (.place .small .s7)
  | .slide .s4 .s8 => .oppWin (.place .small .s4)
  | _ => .oppWin (.slide .s6 .s5))
private def w124 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s5 => .oppWin (.slide .s1 .s5)
  | .slide .s0 .s5 => .oppWin (.place .small .s0)
  | .slide .s0 .s8 => .oppWin (.place .small .s0)
  | .slide .s4 .s5 => .toChild (.place .small .s4) .fh (.R (.L (.R (.R (.R (.L (.R (.R (.R (.L .stop))))))))))
  | .slide .s4 .s8 => .toChild (.slide .s2 .s4) .fh (.R (.L (.R (.R (.R (.L (.R (.R (.R (.R .stop))))))))))
  | _ => .oppWin (.place .small .s5))
private def w125 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .oppWin (.place .medium .s6)
  | .place .medium .s2 => .oppWin (.place .medium .s6)
  | .slide .s4 .s2 => .oppWin (.place .medium .s6)
  | _ => .oppWin (.place .medium .s2))
private def w126 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s4 => .toChild (.slide .s2 .s8) .e (.R (.L (.R (.R (.R (.R (.L (.L (.L (.L .stop))))))))))
  | .place .large .s6 => .oppWin (.slide .s2 .s7)
  | .slide .s0 .s4 => .oppWin (.place .small .s0)
  | .slide .s0 .s6 => .oppWin (.slide .s2 .s7)
  | _ => .oppWin (.slide .s1 .s6))
private def w127 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s5 => .toChild (.slide .s2 .s5) .fh (.R (.L (.R (.R (.R (.R (.L (.L (.L (.R .stop))))))))))
  | .slide .s0 .s5 => .oppWin (.place .small .s0)
  | .slide .s4 .s5 => .toChild (.place .small .s4) .fh (.R (.L (.R (.R (.R (.R (.L (.L (.R (.L .stop))))))))))
  | _ => .oppWin (.place .small .s5))
private def s7 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c8 := { l := .p2 } })
        (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c4 := { l := .p2 }, c6 := { l := .p2 } }))
      (.node
        (.leaf { c0 := { m := .p2 }, c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c6 := { l := .p2 } })
        (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { l := .p2 } })))
    (.node
      (.node
        (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2 }, c3 := { l := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c8 := { m := .p2 } })
        (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { l := .p2 }, c8 := { l := .p2 } }))
      (.node
        (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } })
        (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { m := .p2 } }))))
  (.node
    (.node
      (.node
        (.leaf { c0 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 }, c8 := { m := .p2 } })
        (.leaf { c0 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 } }))
      (.node
        (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c7 := { m := .p2 }, c8 := { l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2 }, c2 := { s := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c8 := { m := .p2 } })))
    (.node
      (.node
        (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, l := .p2 }, c2 := { l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } })
        (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { s := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 } }))
      (.node
        (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, l := .p2 }, c2 := { l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { m := .p2 } })
        (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2 }, c2 := { l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } }))))
private def wt7 : BinTree (Move → DefWitness Move D4) :=
  (.node (.node (.node (.node (.leaf w112) (.leaf w113)) (.node (.leaf w114) (.leaf w115))) (.node (.node (.leaf w116) (.leaf w117)) (.node (.leaf w118) (.leaf w119)))) (.node (.node (.node (.leaf w120) (.leaf w121)) (.node (.leaf w122) (.leaf w123))) (.node (.node (.leaf w124) (.leaf w125)) (.node (.leaf w126) (.leaf w127)))))
private theorem s7_ok : s7.Forall (fun s => ¬ WinsIn gobbletGame 3 s) :=
  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer1.tree1 Layer1.tree1_ok s7 wt7 (by decide)

private def w128 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s6 => .toChild (.slide .s8 .s6) .fd1 (.R (.L (.R (.R (.R (.R (.L (.L (.R (.R .stop))))))))))
  | .slide .s1 .s6 => .toChild (.slide .s7 .s2) .fd1 (.R (.L (.R (.R (.R (.R (.L (.R (.L (.L .stop))))))))))
  | .slide .s4 .s6 => .toChild (.place .small .s4) .fd1 (.R (.L (.R (.R (.R (.R (.L (.R (.L (.R .stop))))))))))
  | _ => .oppWin (.place .small .s6))
private def w129 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s7 => .oppWin (.slide .s8 .s0)
  | .slide .s2 .s7 => .oppWin (.slide .s8 .s0)
  | .slide .s4 .s7 => .oppWin (.slide .s8 .s0)
  | _ => .oppWin (.place .small .s7))
private def w130 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s3 .s0 => .oppWin (.slide .s6 .s8)
  | .slide .s3 .s1 => .oppWin (.slide .s6 .s8)
  | .slide .s4 .s0 => .oppWin (.slide .s6 .s8)
  | .slide .s4 .s1 => .oppWin (.slide .s6 .s8)
  | _ => .oppWin (.slide .s6 .s0))
private def w131 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s1 => .oppWin (.slide .s8 .s6)
  | .place .large .s2 => .oppWin (.slide .s8 .s6)
  | .slide .s4 .s1 => .oppWin (.slide .s8 .s6)
  | .slide .s4 .s2 => .oppWin (.slide .s8 .s6)
  | _ => .oppWin (.slide .s8 .s2))
private def w132 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s5 => .oppWin (.slide .s8 .s0)
  | .place .medium .s5 => .oppWin (.slide .s8 .s0)
  | .slide .s4 .s5 => .oppWin (.slide .s8 .s0)
  | _ => .oppWin (.place .small .s5))
private def w133 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .toChild (.slide .s6 .s8) .e (.R (.L (.R (.R (.R (.R (.L (.R (.R (.L .stop))))))))))
  | .place .medium .s0 => .toChild (.slide .s6 .s0) .e (.R (.L (.R (.R (.R (.R (.L (.R (.R (.R .stop))))))))))
  | .slide .s4 .s0 => .oppWin (.place .small .s4)
  | _ => .oppWin (.place .small .s0))
private def w134 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s3 => .oppWin (.slide .s8 .s7)
  | .place .large .s5 => .oppWin (.slide .s8 .s7)
  | .slide .s0 .s3 => .oppWin (.slide .s8 .s7)
  | .slide .s0 .s5 => .oppWin (.slide .s8 .s7)
  | _ => .oppWin (.slide .s8 .s5))
private def w135 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .oppWin (.slide .s8 .s5)
  | .place .medium .s0 => .oppWin (.slide .s8 .s5)
  | .slide .s1 .s0 => .oppWin (.slide .s8 .s5)
  | _ => .oppWin (.place .small .s0))
private def w136 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s0 => .oppWin (.slide .s8 .s5)
  | .place .medium .s0 => .oppWin (.slide .s8 .s5)
  | .slide .s2 .s0 => .oppWin (.slide .s8 .s5)
  | _ => .oppWin (.place .small .s0))
private def w137 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s2 => .oppWin (.slide .s6 .s7)
  | .place .medium .s2 => .oppWin (.slide .s6 .s7)
  | .slide .s3 .s2 => .oppWin (.slide .s6 .s7)
  | _ => .oppWin (.place .small .s2))
private def w138 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s1 => .oppWin (.slide .s0 .s8)
  | .slide .s3 .s1 => .oppWin (.slide .s0 .s8)
  | .slide .s4 .s1 => .oppWin (.slide .s0 .s8)
  | _ => .oppWin (.place .small .s1))
private def w139 : Move → DefWitness Move D4 :=
  (fun
  | .place .medium .s7 => .oppWin (.slide .s6 .s2)
  | .slide .s0 .s7 => .oppWin (.slide .s6 .s2)
  | .slide .s4 .s7 => .oppWin (.slide .s6 .s2)
  | _ => .oppWin (.place .small .s7))
private def w140 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s8 => .toChild (.place .small .s2) .fv (.R (.L (.R (.R (.R (.R (.R (.L (.L (.L .stop))))))))))
  | .place .medium .s8 => .toChild (.place .small .s2) .fv (.R (.L (.R (.R (.R (.R (.R (.L (.L (.R .stop))))))))))
  | _ => .oppWin (.place .small .s8))
private def w141 : Move → DefWitness Move D4 :=
  (fun
  | .slide .s0 .s2 => .oppWin (.place .small .s0)
  | .slide .s0 .s5 => .oppWin (.slide .s8 .s6)
  | .slide .s1 .s2 => .oppWin (.place .small .s7)
  | .slide .s1 .s5 => .oppWin (.slide .s8 .s6)
  | _ => .oppWin (.slide .s4 .s5))
private def w142 : Move → DefWitness Move D4 :=
  (fun
  | .place .large .s8 => .toChild (.place .medium .s2) .r270 (.R (.L (.R (.R (.R (.R (.R (.L (.R (.L .stop))))))))))
  | .place .medium .s8 => .toChild (.place .medium .s2) .fh (.R (.L (.R (.R (.R (.R (.R (.L (.R (.R .stop))))))))))
  | .slide .s1 .s8 => .oppWin (.place .medium .s2)
  | _ => .oppWin (.place .medium .s8))
private def s8 : BinTree Board :=
  .node
  (.node
    (.node
      (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c7 := { l := .p2 }, c8 := { l := .p2 } })
      (.node
        (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c8 := { l := .p2 } })
        (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 } })))
    (.node
      (.node
        (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { s := .p1, m := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } })
        (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } }))
      (.node
        (.leaf { c1 := { s := .p1, m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 } })
        (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p2 }, c8 := { l := .p2 } }))))
  (.node
    (.node
      (.node
        (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p2 }, c8 := { l := .p2 } })
        (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p2 }, c8 := { l := .p2 } }))
      (.node
        (.leaf { c1 := { s := .p1, m := .p2 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 } })
        (.leaf { c0 := { l := .p2 }, c2 := { l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 } })))
    (.node
      (.node
        (.leaf { c0 := { l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 }, c8 := { l := .p2 } })
        (.leaf { c0 := { l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2 } }))
      (.node
        (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p2 }, c4 := { l := .p2 }, c8 := { l := .p2 } })
        (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 } }))))
private def wt8 : BinTree (Move → DefWitness Move D4) :=
  (.node (.node (.node (.leaf w128) (.node (.leaf w129) (.leaf w130))) (.node (.node (.leaf w131) (.leaf w132)) (.node (.leaf w133) (.leaf w134)))) (.node (.node (.node (.leaf w135) (.leaf w136)) (.node (.leaf w137) (.leaf w138))) (.node (.node (.leaf w139) (.leaf w140)) (.node (.leaf w141) (.leaf w142)))))
private theorem s8_ok : s8.Forall (fun s => ¬ WinsIn gobbletGame 3 s) :=
  not_winsIn_of_checkDefTree gobbletD4Symmetry Layer1.tree1 Layer1.tree1_ok s8 wt8 (by decide)

def tree3C : BinTree Board := (.node (.node (.node s0 s1) (.node s2 s3)) (.node (.node s4 s5) (.node s6 (.node s7 s8))))

theorem tree3C_ok : tree3C.Forall (fun s => ¬ WinsIn gobbletGame 3 s) :=
  ⟨⟨⟨s0_ok, s1_ok⟩, ⟨s2_ok, s3_ok⟩⟩, ⟨⟨s4_ok, s5_ok⟩, ⟨s6_ok, ⟨s7_ok, s8_ok⟩⟩⟩⟩

end Games.GobbletGobblers.LowerBound.Layer3C
