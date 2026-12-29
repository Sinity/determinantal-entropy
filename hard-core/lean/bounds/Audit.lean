import FiveWitness
open HardCoreTransfer HardCoreTransfer.IntPanel

example : IntShift.S = 10^12 := IntShift.scale.1
example : IntShift.p = 361275780001 := IntShift.density.1
example : 361275780000 * IntShift.S < 1000000000000 * IntShift.p := IntShift.strict_gain.1
example : IntShift.power 30 = IntShift.Xpow 30 := IntShift.power_eq 30 (by decide)
example : IntShift.a 30 = 0 := by decide +kernel
example : IntShift.supportP = [0,2,3,4,5,12,13,14,20,21,25] := rfl
example : Combination (IntShift.gap IntShift.power 29) 285 := by
  rw [← IntShift.panelP 29 (by decide) (by decide)]
  exact containsP 29 (by decide) (by decide) 285
example : Combination (matrix 0) 0 := containsP 1 (by decide) (by decide) 0
example : Combination (matrix 1) 285 := containsP 2 (by decide) (by decide) 285
example : Combination (IntShift.panel 28) 285 := IntShift.panel_contains 28 (by decide) 285

-- Local rejection tests.
example : check D0 [gen 0] ([] : List (Basis gen 285)) = false := by decide +kernel
example : check D0 [] [B0] = false := by decide +kernel
example : signs ⟨0, 1, 1, 1, 0⟩ = false := by decide +kernel
example : signs ⟨1, 1, -1, 1, 0⟩ = false := by decide +kernel
example : signs ⟨1, 0, 0, 0, 0⟩ = true := by decide +kernel
example : ¬ ({ F0 with d := F0.d + 1 }).Valid gen 285 := by decide +kernel

example : signs ⟨1, 1, 1, 1, -1⟩ = false := by decide +kernel
example : shapeOK true ⟨1, 0, 0, 0, 0⟩ = true := by decide +kernel
example : shapeOK false ⟨1, 0, 0, 0, 0⟩ = false := by decide +kernel
example : shapeOK true ⟨1, 0, 0, 0, 1⟩ = false := by decide +kernel
