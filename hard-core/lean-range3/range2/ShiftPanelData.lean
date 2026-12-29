import ShiftModel
import IntPanelData

namespace HardCoreTransfer.IntShift

/-- Both verifiers refer to the same 29 integer matrices. -/
def matrix : Nat → Fin 5 → Fin 5 → Int := IntPanel.matrix

end HardCoreTransfer.IntShift
