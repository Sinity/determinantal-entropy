import IntShift
import IntPanelData

/-! Identify the two interfaces to the shared panel and compare the weight rows. -/
namespace HardCoreTransfer.IntShift

theorem weight_eq : w = IntPanel.w := by
  funext i
  exact (show ∀ j, w j = IntPanel.w j by decide +kernel) i

-- Keep the bounded interface even though the two lookups now coincide by definition.
theorem table_eq (k : Nat) (hk : k < 29) : IntPanel.matrix k = matrix k := by
  have _ := hk
  rfl

theorem panel_eq (k : Nat) (hk : k < 29) : IntPanel.matrix k = panel k :=
  (table_eq k hk).trans (matrix_eq k hk)

/-- Rewrite the matrix in the first block directly under a predicate. -/
theorem panelP (n : Nat) (hl : 1 ≤ n) (hu : n ≤ 29) :
    IntPanel.matrix (n - 1) = gap power n := by
  rw [table_eq _ (by omega)]
  exact funext fun i => funext (matrixP n hl hu i)

end HardCoreTransfer.IntShift
