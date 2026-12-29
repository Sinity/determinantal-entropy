import IntPanel
import IntShiftLink

namespace HardCoreTransfer.IntShift

/-- All images, stated directly for recursive powers with no table premise. -/
theorem panel_contains (k : Nat) (hk : k < 29) (i : Fin 286) :
    IntPanel.Combination (panel k) i :=
  panel_eq k hk ▸ IntPanel.contains k hk i

end HardCoreTransfer.IntShift
