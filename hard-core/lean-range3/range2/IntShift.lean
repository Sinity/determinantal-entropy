import ShiftCoordinates
import ShiftIdentity
import ShiftPanelData

/-! Identification of the 29 integer matrices with the scaled gap maps.
All indices are zero-based. Only indices less than 29 are certified. -/
namespace HardCoreTransfer.IntShift

def gap (F : Nat → Square) (n : Nat) := mul11 Q (mul11 (F n) U)

theorem gap_zero : ∀ i j, gap power 0 i j = 0 := by decide +kernel

set_option maxHeartbeats 24000000 in
private theorem first : ∀ k : Fin 29, ∀ i j,
    matrix k.val i j = gap power (k.val + 1) i j := by decide +kernel

theorem matrixP (n : Nat) (hl : 1 ≤ n) (hu : n ≤ 29) :
    ∀ i j, matrix (n - 1) i j = gap power n i j := by
  have h := first ⟨n - 1, by omega⟩
  change ∀ i j, matrix (n - 1) i j = gap power (n - 1 + 1) i j at h
  rwa [show n - 1 + 1 = n by omega] at h

def panel (k : Nat) := gap Xpow (k + 1)

theorem matrix_eq (k : Nat) (hk : k < 29) : matrix k = panel k := by
  funext i j
  have h := matrixP (k + 1) (by omega) (by omega) i j
  rw [gap, power_eq _ (by omega)] at h
  exact h

end HardCoreTransfer.IntShift
