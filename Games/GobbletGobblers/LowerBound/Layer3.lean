import Games.GobbletGobblers.LowerBound.Layer3A
import Games.GobbletGobblers.LowerBound.Layer3B
import Games.GobbletGobblers.LowerBound.Layer3C
import Games.GobbletGobblers.LowerBound.Layer3D

namespace Games.GobbletGobblers.LowerBound.Layer3
open GameTheory
def tree3 : BinTree Board := (.node (.node Layer3A.tree3A Layer3B.tree3B) (.node Layer3C.tree3C Layer3D.tree3D))
theorem tree3_ok : tree3.Forall (fun s => ¬ WinsIn gobbletGame 3 s) := ⟨⟨Layer3A.tree3A_ok, Layer3B.tree3B_ok⟩, ⟨Layer3C.tree3C_ok, Layer3D.tree3D_ok⟩⟩
end Games.GobbletGobblers.LowerBound.Layer3
