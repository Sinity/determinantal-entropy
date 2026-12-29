import DirectLift

/-! Separate client tests of the direct certificate and the exact endpoints. -/

namespace HardCoreTransfer.DirectLift
open FiveLift ConeShift

example (v : V) : P model.B model.U model.R 0 v = 0 := model.RU v

example : P (lin IntShift.X) model.U (lin IntShift.Q) 1 (rays 0) ∈ span rays :=
  panel_mem 1 (by decide) (by decide) 0

example (i : Fin 286) :
    ∃ c : ℝ, 0 < c ∧ P (lin IntShift.X) model.U (lin IntShift.Q) 2 (rays i) = c • model.e :=
  third_return i

example : P (lin IntShift.X) model.U (lin IntShift.Q) 29 (rays 285) ∈ span rays :=
  panel_mem 29 (by decide) (by decide) 285

-- First extrapolation, followed by a case using the result again.
example (v : V) (hv : v ∈ span rays) : P model.B model.U model.R 30 v ∈ span rays :=
  preserves 30 v hv

example (v : V) (hv : v ∈ span rays) : P model.B model.U model.R 35 v ∈ span rays :=
  preserves 35 v hv

example : ∃ W : List (Option Bool) → ℝ, WindowLaw W ∧
    W [some true] = (361275780001 : ℝ) / 1000000000000 := by
  have hs : (10 : ℝ)^12 = 1000000000000 := by
    exact_mod_cast (show (10 : ℕ)^12 = 1000000000000 by decide +kernel)
  rw [← hs]
  exact exists_windowLaw

example : ∃ W : List (Option Bool) → ℝ, WindowLaw W ∧
    (36127578 : ℝ) / 100000000 < W [some true] := by
  have hs : (10 : ℝ)^8 = 100000000 := by
    exact_mod_cast (show (10 : ℕ)^8 = 100000000 by decide +kernel)
  rw [← hs]
  exact strict_windowLaw

#print axioms PowerShift.recurrence
#print axioms PowerShift.tail
#print axioms PowerShift.preserves
#print axioms PowerShift.scaled_preserves
#print axioms row5_vec
#print axioms row11_vec
#print axioms lin_mul5
#print axioms lin_mul11
#print axioms model
#print axioms Q_action
#print axioms X_action
#print axioms density_eq
#print axioms density_strict
#print axioms power_action
#print axioms shift_identity
#print axioms shift
#print axioms ones_mem
#print axioms ray_pos
#print axioms combination_mem
#print axioms gap_action
#print axioms panel_mem
#print axioms third_return
#print axioms preserves
#print axioms windowLaw
#print axioms exists_windowLaw
#print axioms strict_windowLaw

end HardCoreTransfer.DirectLift
