import LongRunVariance.JetEdge
import LongRunVariance.TargetLower
import Mathlib.Algebra.Order.ToIntervalMod

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Set Function

lemma angleJet_start (x : ℝ) : angleJet 0 x = targetWave (1/24) (angle x) := by
  rw [angleJet,target_start]

theorem angleJet_period {m : ℕ} (hm : m ≤ 46) : Periodic (angleJet m) (2*π) := by
  induction m with
  | zero =>
    intro x
    have e : turn (2*π) = 0 := by
      rw [turn,div_self (by positivity)]
      exact AddCircle.coe_period (1:ℝ)
    have h := atom_mass_pos (by norm_num : (0:ℝ)<1/24)
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne')
    rw [angleJet_start,angleJet_start,← density_double (by norm_num : (0:ℝ)<1/24),
      ← density_double (by norm_num : (0:ℝ)<1/24),angle_twice,angle_twice,turn_add,e,add_zero]
  | succ m ih =>
    intro x
    have e : (fun y => angleJet m (y+2*π)) = angleJet m := funext (ih (by omega))
    have d := (angleJet_deriv hm (x+2*π)).scomp (h := fun y : ℝ => y+2*π) x
      ((hasDerivAt_id' x).add_const (2*π))
    rw [comp_def,e,one_smul] at d
    exact smul_right_injective ℂ (by positivity : (1/(4*π):ℝ) ≠ 0)
      (d.unique (angleJet_deriv hm x))

lemma representative (x : ℝ) :
    ∃ y : ℝ, |y| ≤ π ∧ ∀ m ≤ 46, angleJet m y = angleJet m x := by
  obtain ⟨k,h,_⟩ := existsUnique_sub_zsmul_mem_Ioc (by positivity : 0 < 2*π) x (-π)
  refine ⟨x-k • (2*π),abs_le.mpr ⟨h.1.le,by linarith [h.2]⟩,?_⟩
  exact fun _ hm => (angleJet_period hm).sub_zsmul_eq k

#print axioms angleJet_period
#print axioms representative
end
end LongRunVariance.Symbol.Propagation
