/-
# Gobblet Gobblers Lower Bound — Layer 1 (Depth-1 Leaf States)

Verifies `¬ WinsIn gobbletGame 1 s` (no immediate 1-ply winning move) for all
747 canonical leaf positions in the depth-11 defense DAG.
-/

import Games.GobbletGobblers.Symmetry

namespace Games.GobbletGobblers.LowerBound.Layer1

open GameTheory

private def c0 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { s := .p2 }, c3 := { l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { s := .p2 }, c3 := { l := .p2 }, c4 := { l := .p2 }, c5 := { s := .p1 }, c6 := { m := .p2, l := .p1 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { m := .p2 }, c3 := { l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 }, c8 := { s := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p1 }, c4 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { s := .p2 }, c1 := { l := .p1 }, c3 := { l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { m := .p2 } })
            (.leaf { c0 := { s := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { m := .p2 }, c3 := { l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { l := .p1 }, c2 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p1, l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c1 := { l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 }, c7 := { m := .p2 }, c8 := { m := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 } })
            (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2, l := .p1 }, c6 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { l := .p1 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p1 }, c4 := { l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { m := .p1, l := .p2 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p2 }, c2 := { l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p1, l := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p2 }, c8 := { m := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c8 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p1, m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c1 := { s := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c5 := { l := .p1 }, c6 := { l := .p1 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c5 := { l := .p1 }, c6 := { l := .p1 } })
            (.leaf { c0 := { l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 } }))))))
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p2 }, c2 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { l := .p1 }, c2 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { l := .p1 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c6 := { m := .p1, l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { m := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c2 := { l := .p1 }, c3 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p1 } })
            (.leaf { c0 := { m := .p2 }, c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c6 := { m := .p1 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p2, l := .p1 }, c2 := { m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 } })
            (.leaf { c0 := { m := .p2 }, c1 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 } })
            (.leaf { c1 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2 }, c7 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { s := .p1 }, c6 := { l := .p1 }, c8 := { s := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c6 := { l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2, l := .p1 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1 }, c4 := { l := .p2 } })
            (.leaf { c0 := { s := .p2 }, c1 := { l := .p1 }, c3 := { l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { s := .p1, m := .p2, l := .p1 }, c7 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { s := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { s := .p1, m := .p2 }, c3 := { l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { m := .p2 }, c2 := { l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1, l := .p2 }, c8 := { m := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p1 }, c6 := { l := .p1 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p2, l := .p1 }, c2 := { m := .p2 }, c3 := { s := .p1, m := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1, l := .p2 } })
            (.leaf { c1 := { l := .p1 }, c3 := { s := .p1, m := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1, l := .p2 }, c7 := { m := .p2 }, c8 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c2 := { s := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c8 := { s := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p1 }, c4 := { m := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { l := .p1 }, c2 := { l := .p2 }, c4 := { m := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 } }))))))
private theorem c0_ok : c0.Forall (fun s => ¬ WinsIn gobbletGame 1 s) :=
  BinTree.forall_of_all (fun _ h => not_winsIn_one_of_checkNoMate1 h) (by decide)

private def c1 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p2 }, c2 := { l := .p1 }, c5 := { m := .p1 }, c6 := { s := .p1, l := .p2 }, c7 := { m := .p1 }, c8 := { l := .p2 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { m := .p1 }, c2 := { l := .p2 }, c4 := { m := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 } }))
          (.node
            (.leaf { c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { m := .p2 }, c4 := { m := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 }, c8 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p1 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c6 := { s := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 }, c8 := { s := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { s := .p1 }, c6 := { l := .p1 }, c8 := { s := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { m := .p1 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p2, l := .p1 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2 }, c1 := { l := .p1 }, c3 := { l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c1 := { l := .p1 }, c2 := { s := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { m := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { m := .p1 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { l := .p1 }, c2 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c6 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { s := .p1, m := .p2 }, c1 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c1 := { l := .p1 }, c2 := { s := .p1, m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { l := .p1 }, c6 := { s := .p1, m := .p2 }, c7 := { m := .p1 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c5 := { m := .p1 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p2 }, c1 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { m := .p2 } })
            (.leaf { c1 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { m := .p1, l := .p2 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1 } })
            (.leaf { c0 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c5 := { m := .p1, l := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p1, m := .p2 }, c5 := { m := .p1, l := .p2 } }))))))
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c7 := { s := .p1 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c5 := { l := .p1 }, c6 := { s := .p1 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p1 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2, l := .p1 }, c6 := { s := .p1, l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c2 := { s := .p1, l := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c3 := { s := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { m := .p1 }, c3 := { m := .p2 }, c5 := { l := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { s := .p1, l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { s := .p1, m := .p2 }, c1 := { l := .p1 }, c3 := { s := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c1 := { l := .p1 }, c2 := { s := .p1, m := .p2 }, c3 := { s := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2 }, c1 := { m := .p1 }, c4 := { l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p1 }, c5 := { s := .p1, l := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p2 }, c1 := { l := .p1 }, c3 := { s := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { m := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { s := .p1, l := .p1 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { s := .p1, m := .p1, l := .p2 }, c3 := { l := .p1 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c5 := { l := .p1 }, c6 := { s := .p1, m := .p1, l := .p2 }, c8 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { s := .p1, m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c1 := { m := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { l := .p2 }, c8 := { s := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p1 }, c4 := { l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1, l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p2 }, c3 := { l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c3 := { l := .p2 }, c4 := { m := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2 }, c5 := { l := .p1 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } }))))))
private theorem c1_ok : c1.Forall (fun s => ¬ WinsIn gobbletGame 1 s) :=
  BinTree.forall_of_all (fun _ h => not_winsIn_one_of_checkNoMate1 h) (by decide)

private def c2 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { s := .p2 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c2 := { l := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { s := .p2 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { m := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { m := .p2 }, c6 := { m := .p2, l := .p1 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { m := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1 }, c6 := { s := .p2 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c1 := { l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { s := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { m := .p2 } })
            (.leaf { c1 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c3 := { m := .p2, l := .p1 }, c4 := { m := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p2 }, c4 := { m := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c8 := { l := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { s := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c8 := { l := .p2 } })
            (.leaf { c1 := { l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { s := .p2 }, c5 := { s := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { m := .p2 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2, l := .p1 }, c7 := { m := .p2 } })
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { m := .p2 }, c8 := { l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { s := .p2 }, c3 := { m := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c8 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p2 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c8 := { l := .p2 } })
            (.leaf { c1 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { s := .p2 }, c7 := { m := .p2 } }))))))
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c8 := { l := .p2 } })
            (.leaf { c1 := { m := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c6 := { l := .p1 } })
            (.leaf { c1 := { l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { s := .p2 }, c7 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p2 }, c8 := { l := .p2 } })
            (.leaf { c1 := { m := .p2 }, c2 := { s := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c7 := { l := .p2 } })
            (.leaf { c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { m := .p2 }, c8 := { l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { s := .p1, m := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { s := .p1, m := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { s := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c8 := { l := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { l := .p1 }, c2 := { l := .p2 }, c3 := { s := .p1, l := .p2 }, c4 := { s := .p2 }, c7 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { s := .p1, m := .p2 }, c1 := { s := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c1 := { s := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { s := .p1, m := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { s := .p1, m := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { l := .p1 }, c6 := { l := .p1 } })
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { m := .p2 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, l := .p2 }, c2 := { l := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p1, l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c1 := { l := .p1 }, c3 := { s := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p1, l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c3 := { s := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { l := .p2 } })
            (.leaf { c2 := { l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c5 := { l := .p2 }, c6 := { m := .p2 }, c8 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { m := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { l := .p2 }, c8 := { l := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { l := .p2 } }))))))
private theorem c2_ok : c2.Forall (fun s => ¬ WinsIn gobbletGame 1 s) :=
  BinTree.forall_of_all (fun _ h => not_winsIn_one_of_checkNoMate1 h) (by decide)

private def c3 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 }, c8 := { l := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { l := .p2 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 } })
            (.leaf { c0 := { s := .p2 }, c1 := { l := .p1 }, c2 := { l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1 }, c7 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { m := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 }, c8 := { m := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { m := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c1 := { s := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, l := .p2 }, c2 := { l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 }, c8 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { m := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c3 := { l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p2 }, c2 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { l := .p2 }, c8 := { l := .p2 } })
            (.leaf { c1 := { m := .p2 }, c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c1 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p2 }, c1 := { l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p2 }, c4 := { m := .p2 }, c6 := { l := .p1 } })
            (.leaf { c0 := { l := .p1 }, c1 := { l := .p2 }, c2 := { l := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p1, l := .p2 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 } })
            (.leaf { c2 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 } })
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c2 := { m := .p1, l := .p2 }, c3 := { m := .p2, l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { l := .p2 } }))))))
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c2 := { s := .p1, l := .p2 }, c3 := { m := .p2, l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { l := .p2 } })
            (.leaf { c1 := { l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1, l := .p2 }, c7 := { m := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { m := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { s := .p2 }, c7 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { s := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { m := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { s := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { l := .p1 }, c2 := { l := .p2 }, c3 := { s := .p1, l := .p2 }, c4 := { s := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { s := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } })))
        (.node
          (.node
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { l := .p2 } })
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { l := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1 }, c4 := { l := .p1 }, c5 := { s := .p2 }, c7 := { m := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { m := .p2, l := .p1 }, c3 := { s := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1 }, c4 := { l := .p1 }, c5 := { l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { s := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { s := .p1 }, c7 := { m := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { m := .p1, l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p2, l := .p1 }, c3 := { l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1 }, c6 := { m := .p1, l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c1 := { l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p2, l := .p1 }, c3 := { l := .p2 }, c4 := { s := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 }, c7 := { m := .p2 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { m := .p1 }, c4 := { l := .p1 }, c5 := { l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c2 := { m := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } }))))))
private theorem c3_ok : c3.Forall (fun s => ¬ WinsIn gobbletGame 1 s) :=
  BinTree.forall_of_all (fun _ h => not_winsIn_one_of_checkNoMate1 h) (by decide)

private def c4 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c2 := { m := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { s := .p1, l := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { m := .p2, l := .p1 }, c3 := { s := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { s := .p1 }, c4 := { l := .p1 }, c5 := { l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c2 := { s := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { s := .p1 }, c7 := { m := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c1 := { s := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 } })
            (.leaf { c1 := { m := .p2, l := .p1 }, c3 := { l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1 }, c6 := { m := .p1, l := .p2 }, c7 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p2, l := .p1 }, c3 := { l := .p2 }, c4 := { s := .p2 }, c5 := { s := .p1 }, c6 := { l := .p1 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2, l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p2 }, c1 := { l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { m := .p1 } })
            (.leaf { c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { m := .p1 }, c8 := { s := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c2 := { s := .p2 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { m := .p1 }, c8 := { l := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { s := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 } })
            (.leaf { c1 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p2 }, c5 := { s := .p1 }, c6 := { l := .p1 }, c7 := { m := .p2 }, c8 := { s := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c2 := { s := .p2 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { s := .p1 }, c8 := { l := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { m := .p2, l := .p1 }, c4 := { m := .p2, l := .p1 }, c7 := { l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { m := .p2, l := .p1 }, c4 := { m := .p2, l := .p1 }, c7 := { l := .p2 } })
            (.leaf { c1 := { m := .p2, l := .p1 }, c3 := { s := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c7 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c3 := { m := .p2 }, c4 := { m := .p2, l := .p1 }, c5 := { l := .p2 }, c8 := { l := .p2 } })
            (.leaf { c2 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { m := .p2 }, c5 := { l := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p2, l := .p1 }, c4 := { m := .p2, l := .p1 }, c7 := { l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1 }, c2 := { l := .p2 }, c3 := { m := .p2 }, c4 := { s := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { l := .p1 }, c2 := { l := .p2 }, c4 := { s := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2 }, c4 := { s := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c8 := { l := .p2 } }))))))
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { s := .p1 }, c2 := { l := .p2 }, c3 := { m := .p2 }, c4 := { s := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { l := .p1 }, c2 := { l := .p2 }, c4 := { s := .p2 }, c5 := { s := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { m := .p2 }, c4 := { s := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c8 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c4 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c4 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c8 := { m := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c6 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { m := .p2 }, c6 := { m := .p2, l := .p1 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c7 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { m := .p1 }, c7 := { m := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c3 := { s := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c7 := { m := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { s := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { s := .p1 }, c7 := { m := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { l := .p2 }, c2 := { s := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { l := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1 }, c6 := { s := .p2 }, c7 := { m := .p2 } })
            (.leaf { c1 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 }, c7 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1 }, c6 := { s := .p2 }, c7 := { m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, l := .p2 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { s := .p2 }, c7 := { m := .p2 } }))))))
private theorem c4_ok : c4.Forall (fun s => ¬ WinsIn gobbletGame 1 s) :=
  BinTree.forall_of_all (fun _ h => not_winsIn_one_of_checkNoMate1 h) (by decide)

private def c5 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p1, l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p1 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c8 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { m := .p2 }, c8 := { m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c8 := { m := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p2, l := .p1 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c6 := { m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c6 := { l := .p1 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1 }, c8 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c5 := { s := .p1 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2, l := .p1 } })
            (.leaf { c0 := { s := .p1, m := .p2 }, c1 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { s := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2, l := .p1 } }))))))
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { m := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p1, l := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c7 := { m := .p1, l := .p2 }, c8 := { m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p1 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { s := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c8 := { m := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1 }, c6 := { m := .p2 }, c8 := { l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { s := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 } }))
          (.node
            (.leaf { c0 := { m := .p2 }, c1 := { l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { s := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p1 }, c6 := { s := .p2 }, c8 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { s := .p1, m := .p2 }, c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1 }, c6 := { m := .p2 }, c7 := { m := .p2 } })
            (.leaf { c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { s := .p1, m := .p2 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 }, c8 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p1 }, c7 := { m := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { m := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p1 } })))
        (.node
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } }))))))
private theorem c5_ok : c5.Forall (fun s => ¬ WinsIn gobbletGame 1 s) :=
  BinTree.forall_of_all (fun _ h => not_winsIn_one_of_checkNoMate1 h) (by decide)

private def c6 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { s := .p1, m := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c4 := { m := .p2 }, c6 := { m := .p1, l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 }, c7 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { m := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2 }, c1 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p1, l := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { m := .p2 }, c3 := { s := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2 }, c1 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { m := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p1, l := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { m := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 } })
            (.leaf { c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c7 := { m := .p2 } }))))))
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c1 := { l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } })))
        (.node
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c8 := { l := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c6 := { l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { s := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { l := .p2 } })
            (.leaf { c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p2, l := .p1 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1 }, c6 := { s := .p2 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1 }, c6 := { s := .p2 }, c7 := { m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c8 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { s := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p1, l := .p2 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c1 := { m := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p1 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c7 := { l := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { s := .p2 }, c8 := { l := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } }))))))
private theorem c6_ok : c6.Forall (fun s => ¬ WinsIn gobbletGame 1 s) :=
  BinTree.forall_of_all (fun _ h => not_winsIn_one_of_checkNoMate1 h) (by decide)

private def c7 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p2 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c8 := { l := .p2 } })
            (.leaf { c1 := { m := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 }, c8 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { s := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p2 }, c6 := { l := .p1 } })
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p1 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c7 := { s := .p1, m := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p1 } })
            (.leaf { c0 := { s := .p1, m := .p2 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { s := .p1, m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c7 := { s := .p1 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { s := .p1, m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1 }, c6 := { s := .p2 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { s := .p1, m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { s := .p2 }, c5 := { m := .p1 }, c8 := { l := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { s := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { s := .p2 }, c8 := { l := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { s := .p2 }, c8 := { l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c8 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { s := .p2 }, c8 := { l := .p2 } }))))))
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { s := .p1, m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1 }, c6 := { s := .p2 }, c8 := { l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { s := .p1, m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { s := .p2 }, c5 := { s := .p1 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { s := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { l := .p2 } })
            (.leaf { c0 := { s := .p2 }, c1 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { l := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { l := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { s := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p2 }, c2 := { s := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } })
            (.leaf { c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } })
            (.leaf { c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } })
            (.leaf { c1 := { l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p1 }, c6 := { s := .p2 }, c7 := { m := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p2 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c5 := { s := .p1 }, c6 := { s := .p2 }, c7 := { m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { s := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { l := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { s := .p1, m := .p2 }, c7 := { m := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p2 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { m := .p1 }, c7 := { m := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c3 := { s := .p1, l := .p2 }, c4 := { l := .p1 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1 }, c4 := { l := .p1 }, c5 := { l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { s := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } }))))))
private theorem c7_ok : c7.Forall (fun s => ¬ WinsIn gobbletGame 1 s) :=
  BinTree.forall_of_all (fun _ h => not_winsIn_one_of_checkNoMate1 h) (by decide)

private def c8 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { s := .p1 }, c7 := { m := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { m := .p1 }, c4 := { l := .p1 }, c5 := { l := .p2 }, c7 := { m := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p1, l := .p2 }, c2 := { m := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { l := .p2 }, c2 := { m := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 }, c6 := { s := .p1, l := .p2 }, c8 := { s := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c7 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { s := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c1 := { s := .p1, l := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { m := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { m := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1 }, c6 := { m := .p1, l := .p2 }, c7 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p2 }, c4 := { s := .p2 }, c5 := { s := .p1 }, c6 := { l := .p1 }, c7 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c5 := { m := .p2 }, c6 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1 }, c7 := { m := .p2 }, c8 := { s := .p2 } }))
          (.node
            (.leaf { c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2, l := .p1 }, c6 := { m := .p1 }, c8 := { s := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 } })
            (.leaf { c2 := { s := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2, l := .p1 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 } })
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 }, c7 := { m := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { s := .p2 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2, l := .p1 }, c6 := { m := .p1 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { l := .p2 } })
            (.leaf { c1 := { s := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 } }))))))
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p2 }, c5 := { s := .p1 }, c6 := { l := .p1 }, c7 := { m := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { s := .p2 }, c3 := { m := .p2 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2, l := .p1 }, c6 := { s := .p1 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } })))
        (.node
          (.node
            (.leaf { c0 := { s := .p1, l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c2 := { l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } })
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p2 } }))
          (.node
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c4 := { l := .p2 }, c5 := { l := .p2 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { l := .p2 }, c8 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p2 } })
            (.leaf { c0 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, l := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p2 } })
            (.leaf { c1 := { s := .p1, l := .p2 }, c2 := { l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p2, l := .p1 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { l := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p1 }, c5 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c8 := { l := .p2 } })
            (.leaf { c1 := { s := .p1, m := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { l := .p2 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { s := .p1, m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 }, c8 := { l := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { s := .p1, m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { s := .p1, m := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } })
            (.leaf { c2 := { m := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2 }, c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c6 := { m := .p1 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2 }, c4 := { l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1 }, c4 := { s := .p2 }, c6 := { l := .p2 } }))))))
private theorem c8_ok : c8.Forall (fun s => ¬ WinsIn gobbletGame 1 s) :=
  BinTree.forall_of_all (fun _ h => not_winsIn_one_of_checkNoMate1 h) (by decide)

private def c9 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p2 }, c4 := { s := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { s := .p1, l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { s := .p1 }, c4 := { s := .p2 }, c6 := { l := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c6 := { s := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p2 }, c4 := { s := .p2 }, c5 := { s := .p1 }, c6 := { m := .p2, l := .p1 }, c8 := { l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c6 := { l := .p2 }, c8 := { l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p2 }, c1 := { l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c6 := { l := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p1 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c6 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c1 := { l := .p1 }, c2 := { l := .p2 }, c4 := { m := .p2 }, c5 := { m := .p1 }, c6 := { s := .p1, m := .p2, l := .p1 }, c7 := { l := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c2 := { s := .p2 }, c3 := { l := .p2 }, c4 := { m := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c6 := { l := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c6 := { l := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c1 := { l := .p1 }, c2 := { l := .p2 }, c4 := { m := .p2 }, c5 := { s := .p1 }, c6 := { s := .p1, m := .p2, l := .p1 }, c7 := { l := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c2 := { s := .p2 }, c3 := { l := .p2 }, c4 := { m := .p2 }, c5 := { l := .p1 }, c6 := { s := .p1 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { s := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { s := .p1, l := .p2 }, c2 := { s := .p1, m := .p2 }, c4 := { l := .p1 }, c8 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { s := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c8 := { l := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { s := .p1, l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c6 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { s := .p1, l := .p2 }, c2 := { s := .p2 }, c4 := { m := .p2, l := .p1 }, c8 := { l := .p2 } })
            (.leaf { c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { s := .p1, l := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { m := .p2, l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p2 } })
            (.leaf { c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } }))
          (.node
            (.leaf { c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1, l := .p2 }, c8 := { m := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1 }, c6 := { l := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c4 := { l := .p2 } }))
          (.node
            (.leaf { c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 } }))))))
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p2 }, c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { l := .p2 } })
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1, l := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2 }, c4 := { m := .p2, l := .p1 }, c7 := { s := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { m := .p2, l := .p1 }, c6 := { s := .p1, m := .p2 }, c7 := { s := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { s := .p1 }, c2 := { m := .p1, l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p2, l := .p1 }, c8 := { m := .p2 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, l := .p1 }, c4 := { m := .p2 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2 }, c5 := { m := .p1 }, c6 := { s := .p2, l := .p1 }, c8 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { s := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { s := .p1, l := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { m := .p1 } }))))
      (.node
        (.node
          (.node
            (.leaf { c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { m := .p1, l := .p2 }, c7 := { m := .p2 } })
            (.leaf { c0 := { m := .p2 }, c2 := { s := .p1, l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { m := .p1 }, c2 := { s := .p1, l := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { l := .p1 } })
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { s := .p1, l := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { m := .p1 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p1 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p2 }, c3 := { m := .p1, l := .p2 }, c5 := { m := .p1 } }))
          (.node
            (.leaf { c0 := { s := .p2 }, c1 := { l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { s := .p1, m := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { l := .p1 }, c2 := { m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { s := .p1, l := .p2 }, c5 := { m := .p1 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p2 }, c1 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { s := .p1, l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c5 := { m := .p1, l := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { s := .p1, m := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 }, c8 := { s := .p2 } })
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, l := .p1 }, c4 := { m := .p1, l := .p2 }, c5 := { m := .p1, l := .p2 }, c8 := { m := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { l := .p1 }, c4 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c2 := { l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p1, l := .p2 }, c5 := { m := .p2 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p2 }, c2 := { l := .p1 }, c4 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { l := .p1 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p1 }, c4 := { m := .p1, l := .p2 }, c5 := { s := .p1, l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p2 }, c1 := { m := .p2, l := .p1 }, c3 := { s := .p1, l := .p2 }, c4 := { m := .p1, l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 }, c8 := { s := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p1 }, c4 := { m := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c4 := { l := .p1 }, c6 := { m := .p2 }, c8 := { l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c6 := { s := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c1 := { l := .p1 }, c2 := { s := .p1, l := .p2 }, c4 := { m := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { l := .p2 }, c8 := { s := .p2 } }))))))
private theorem c9_ok : c9.Forall (fun s => ¬ WinsIn gobbletGame 1 s) :=
  BinTree.forall_of_all (fun _ h => not_winsIn_one_of_checkNoMate1 h) (by decide)

private def c10 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { l := .p2 }, c4 := { m := .p2 }, c5 := { l := .p1 }, c6 := { m := .p2, l := .p1 }, c8 := { s := .p2 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c6 := { s := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c1 := { l := .p1 }, c2 := { s := .p1, l := .p2 }, c4 := { m := .p2 }, c5 := { s := .p1 }, c6 := { m := .p2, l := .p1 }, c7 := { l := .p2 }, c8 := { s := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { s := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { l := .p2 }, c4 := { m := .p2 }, c5 := { l := .p1 }, c6 := { m := .p2, l := .p1 }, c8 := { s := .p2 } })
            (.leaf { c0 := { s := .p2 }, c1 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { m := .p2, l := .p1 }, c6 := { s := .p1, l := .p2 } }))
          (.node
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { l := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p1 }, c4 := { l := .p2 }, c6 := { s := .p1, l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { m := .p1, l := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p2 }, c2 := { m := .p2, l := .p1 }, c5 := { m := .p1 }, c6 := { s := .p1, l := .p2 }, c8 := { l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p2 }, c2 := { l := .p1 }, c6 := { m := .p1, l := .p2 }, c8 := { s := .p1, l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { s := .p1 }, c4 := { l := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { s := .p1, l := .p2 }, c6 := { s := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { m := .p2 }, c2 := { m := .p2, l := .p1 }, c5 := { s := .p1 }, c6 := { s := .p1, l := .p2 }, c8 := { l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { m := .p2 }, c5 := { s := .p1, l := .p2 }, c6 := { m := .p2, l := .p1 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p2 }, c2 := { l := .p1 }, c6 := { s := .p1, l := .p2 }, c8 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { m := .p2, l := .p1 }, c6 := { s := .p1, l := .p2 } }))
          (.node
            (.leaf { c1 := { m := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { l := .p1 }, c6 := { s := .p1, l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { l := .p1 }, c2 := { m := .p2, l := .p1 }, c5 := { m := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p2 }, c6 := { s := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p1 }, c1 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c5 := { m := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { m := .p2 }, c4 := { l := .p1 }, c6 := { m := .p2 }, c8 := { l := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p2, l := .p1 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p2 }, c1 := { m := .p1 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p2, l := .p1 }, c6 := { s := .p1, l := .p2 } }))
          (.node
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { m := .p2, l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { s := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c2 := { s := .p1, l := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p2, l := .p1 }, c6 := { s := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p2, l := .p1 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { m := .p2, l := .p1 }, c5 := { s := .p1, l := .p2 }, c6 := { s := .p1, l := .p2 } }))))))
  (.node
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { s := .p1 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c2 := { s := .p1, l := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { m := .p2, l := .p1 } }))
          (.node
            (.leaf { c0 := { s := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p1 }, c4 := { l := .p1 }, c5 := { l := .p2 }, c6 := { m := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { l := .p2 }, c4 := { s := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 } })))
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { l := .p2 }, c4 := { s := .p2 }, c5 := { m := .p1 }, c6 := { m := .p2, l := .p1 } })
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { m := .p1, l := .p1 }, c4 := { m := .p2 }, c5 := { l := .p2 }, c6 := { s := .p1, l := .p2 }, c8 := { s := .p2 } }))
          (.node
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { m := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { l := .p2 }, c6 := { s := .p1, l := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c6 := { s := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { s := .p2 }, c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { m := .p2, l := .p1 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, l := .p2 }, c8 := { s := .p2 } })))
        (.node
          (.node
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { l := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { s := .p1, l := .p2 }, c4 := { l := .p1 }, c8 := { m := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { s := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { s := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { s := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p2 }, c6 := { s := .p1, l := .p2 } })))))
    (.node
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p2 }, c1 := { s := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c4 := { m := .p2, l := .p1 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { m := .p2 }, c5 := { s := .p1, l := .p2 }, c6 := { s := .p1, l := .p2 }, c8 := { s := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } })))
        (.node
          (.node
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { m := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p1 }, c6 := { s := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p2, l := .p1 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { s := .p1, l := .p2 }, c8 := { s := .p2 } }))))
      (.node
        (.node
          (.node
            (.leaf { c0 := { s := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c1 := { l := .p2 }, c2 := { s := .p1, l := .p1 }, c3 := { m := .p1 }, c6 := { m := .p1, l := .p2 } }))
          (.node
            (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { s := .p1 }, c2 := { s := .p1, l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p2, l := .p1 }, c8 := { m := .p2 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, l := .p1 }, c4 := { m := .p2 }, c6 := { m := .p1, l := .p2 } })))
        (.node
          (.node
            (.leaf { c0 := { s := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p1 }, c4 := { m := .p2 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { s := .p1, l := .p2 }, c1 := { m := .p1 }, c2 := { s := .p1, l := .p2 }, c4 := { s := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { m := .p2, l := .p1 } }))
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c3 := { m := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 }, c8 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { s := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { s := .p1, l := .p2 }, c4 := { s := .p1, l := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { m := .p1 } }))))))
private theorem c10_ok : c10.Forall (fun s => ¬ WinsIn gobbletGame 1 s) :=
  BinTree.forall_of_all (fun _ h => not_winsIn_one_of_checkNoMate1 h) (by decide)

private def c11 : BinTree Board :=
  .node
  (.node
    (.node
      (.node
        (.node
          (.leaf { c0 := { m := .p2 }, c2 := { s := .p1, l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p1, l := .p2 } })
          (.leaf { c0 := { m := .p2 }, c2 := { s := .p1, m := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p1, l := .p2 } }))
        (.node
          (.leaf { c0 := { m := .p2 }, c2 := { s := .p1, l := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { m := .p1, l := .p2 }, c6 := { s := .p1, l := .p2 } })
          (.node
            (.leaf { c0 := { m := .p2 }, c2 := { s := .p1, m := .p1 }, c3 := { m := .p2, l := .p1 }, c4 := { m := .p1, l := .p2 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c5 := { s := .p1, m := .p2, l := .p1 }, c6 := { m := .p1, l := .p2 } }))))
      (.node
        (.node
          (.leaf { c0 := { m := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { l := .p1 }, c4 := { l := .p2 }, c6 := { m := .p1, l := .p2 } })
          (.leaf { c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p2 }, c8 := { s := .p2 } }))
        (.node
          (.leaf { c0 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { l := .p2 } })
          (.node
            (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1, l := .p2 }, c8 := { s := .p2 } })
            (.leaf { c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c5 := { m := .p1, l := .p2 }, c6 := { m := .p1, l := .p2 } })))))
    (.node
      (.node
        (.node
          (.leaf { c0 := { s := .p2 }, c1 := { m := .p1 }, c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1, l := .p2 } })
          (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { s := .p2 }, c3 := { m := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2, l := .p1 }, c6 := { m := .p1 } }))
        (.node
          (.leaf { c0 := { s := .p1, m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1 }, c6 := { l := .p2 } })
          (.node
            (.leaf { c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1, l := .p2 }, c6 := { s := .p1, m := .p2 }, c8 := { s := .p2 } })
            (.leaf { c1 := { s := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c5 := { m := .p1, l := .p2 } }))))
      (.node
        (.node
          (.leaf { c2 := { s := .p1, m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { m := .p1, l := .p2 }, c8 := { s := .p2 } })
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c6 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p1 }, c2 := { s := .p1, l := .p2 }, c5 := { s := .p1, m := .p2, l := .p1 }, c6 := { m := .p1, l := .p2 }, c8 := { m := .p2 } })))
        (.node
          (.leaf { c0 := { l := .p2 }, c1 := { s := .p1, m := .p2, l := .p1 }, c2 := { m := .p2, l := .p1 }, c3 := { m := .p1 }, c5 := { s := .p1, l := .p2 } })
          (.node
            (.leaf { c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, l := .p2 }, c6 := { m := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1 }, c6 := { l := .p2 } }))))))
  (.node
    (.node
      (.node
        (.node
          (.leaf { c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, l := .p2 }, c8 := { s := .p2 } })
          (.leaf { c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p1, l := .p2 } }))
        (.node
          (.leaf { c2 := { m := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2 }, c6 := { m := .p1, l := .p2 } })
          (.node
            (.leaf { c1 := { m := .p1, l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c5 := { s := .p1, l := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { s := .p2 }, c3 := { s := .p1, l := .p2 }, c4 := { l := .p2 }, c5 := { s := .p1, m := .p2, l := .p1 }, c6 := { m := .p1 } }))))
      (.node
        (.node
          (.leaf { c0 := { m := .p2, l := .p1 }, c4 := { m := .p1, l := .p2 }, c5 := { s := .p1, m := .p2, l := .p1 }, c6 := { m := .p1, l := .p2 } })
          (.node
            (.leaf { c0 := { m := .p2, l := .p1 }, c4 := { s := .p1, l := .p2 }, c5 := { s := .p1, m := .p2, l := .p1 }, c6 := { m := .p1, l := .p2 } })
            (.leaf { c0 := { l := .p2 }, c2 := { m := .p2, l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { s := .p2 }, c5 := { s := .p1, l := .p2 } })))
        (.node
          (.leaf { c0 := { l := .p2 }, c2 := { s := .p2 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { m := .p2, l := .p1 }, c5 := { s := .p1, l := .p2 } })
          (.node
            (.leaf { c2 := { l := .p1 }, c3 := { s := .p1, m := .p2, l := .p1 }, c4 := { m := .p2 }, c5 := { s := .p1, l := .p2 }, c6 := { l := .p2 }, c8 := { s := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { l := .p1 }, c2 := { m := .p2, l := .p1 }, c4 := { s := .p1, l := .p2 }, c6 := { m := .p1 }, c7 := { l := .p2 } })))))
    (.node
      (.node
        (.node
          (.leaf { c2 := { m := .p1, l := .p1 }, c3 := { l := .p1 }, c4 := { s := .p1, l := .p2 }, c5 := { l := .p2 }, c6 := { m := .p2 }, c8 := { m := .p2 } })
          (.leaf { c0 := { l := .p1 }, c1 := { m := .p2, l := .p1 }, c2 := { m := .p2 }, c3 := { l := .p2 }, c4 := { s := .p1, l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p1 } }))
        (.node
          (.leaf { c0 := { m := .p1, l := .p2 }, c1 := { l := .p1 }, c4 := { s := .p1, l := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 }, c7 := { m := .p2 } })
          (.node
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p2, l := .p1 }, c3 := { l := .p2 }, c4 := { s := .p1, l := .p2 }, c5 := { m := .p1 }, c6 := { m := .p1 } })
            (.leaf { c1 := { l := .p1 }, c2 := { m := .p1, l := .p2 }, c3 := { m := .p1 }, c4 := { s := .p1, l := .p2 }, c7 := { m := .p2 } }))))
      (.node
        (.node
          (.leaf { c0 := { m := .p2, l := .p1 }, c2 := { m := .p2 }, c3 := { l := .p2 }, c4 := { s := .p1, l := .p2 }, c5 := { l := .p1 }, c6 := { m := .p1 } })
          (.node
            (.leaf { c0 := { m := .p2 }, c1 := { m := .p2, l := .p1 }, c2 := { l := .p1 }, c3 := { m := .p1 }, c4 := { s := .p1, l := .p2 }, c5 := { l := .p2 } })
            (.leaf { c0 := { m := .p2 }, c1 := { l := .p1 }, c3 := { l := .p2 }, c4 := { s := .p1, l := .p2 }, c5 := { m := .p1 }, c6 := { l := .p1 }, c7 := { m := .p2 } })))
        (.node
          (.leaf { c1 := { m := .p2, l := .p1 }, c2 := { m := .p2 }, c3 := { m := .p1 }, c4 := { s := .p1, l := .p2 }, c5 := { l := .p2 } })
          (.node
            (.leaf { c1 := { l := .p1 }, c3 := { m := .p1 }, c4 := { s := .p1, l := .p2 }, c5 := { l := .p2 }, c7 := { m := .p2 }, c8 := { m := .p2 } })
            (.leaf { c0 := { m := .p2, l := .p1 }, c4 := { s := .p1, l := .p2 }, c5 := { m := .p2, l := .p1 }, c6 := { m := .p1, l := .p2 } }))))))
private theorem c11_ok : c11.Forall (fun s => ¬ WinsIn gobbletGame 1 s) :=
  BinTree.forall_of_all (fun _ h => not_winsIn_one_of_checkNoMate1 h) (by decide)

def tree1 : BinTree Board := (.node (.node (.node c0 (.node c1 c2)) (.node c3 (.node c4 c5))) (.node (.node c6 (.node c7 c8)) (.node c9 (.node c10 c11))))

theorem tree1_ok : tree1.Forall (fun s => ¬ WinsIn gobbletGame 1 s) :=
  ⟨⟨⟨c0_ok, ⟨c1_ok, c2_ok⟩⟩, ⟨c3_ok, ⟨c4_ok, c5_ok⟩⟩⟩, ⟨⟨c6_ok, ⟨c7_ok, c8_ok⟩⟩, ⟨c9_ok, ⟨c10_ok, c11_ok⟩⟩⟩⟩

end Games.GobbletGobblers.LowerBound.Layer1
