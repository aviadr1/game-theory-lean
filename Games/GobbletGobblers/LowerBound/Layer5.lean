import Games.GobbletGobblers.LowerBound.Layer5A
import Games.GobbletGobblers.LowerBound.Layer5B

namespace Games.GobbletGobblers.LowerBound.Layer5
open GameTheory
def tree5 : BinTree Board := (.node Layer5A.tree5A Layer5B.tree5B)
theorem tree5_ok : tree5.Forall (fun s => ¬ WinsIn gobbletGame 5 s) := ⟨Layer5A.tree5A_ok, Layer5B.tree5B_ok⟩
end Games.GobbletGobblers.LowerBound.Layer5
