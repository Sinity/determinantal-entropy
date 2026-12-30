import LongRunVariance.JetTail
import LongRunVariance.PhaseDifference

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

theorem jet_difference {a h : ℝ} (ha : 0 < a) (hp : 0 ≤ h) (hu : h ≤ 1) (t : ℝ) :
    ‖targetJet a 46 (angle (t+2*h)) - 2*targetJet a 46 (angle (t+h)) +
      targetJet a 46 (angle t)‖ ≤ 4*(9*tailConst a)*h := by
  have p := tailConst_pos ha
  apply difference_tail hp hu (by positivity)
    (((jet_sum ha (t+2*h)).sub ((jet_sum ha (t+h)).mul_left 2)).add (jet_sum ha t))
  intro j
  rw [mul_left_comm (2:ℂ),← mul_sub,← mul_add,phase_second,norm_mul,norm_mul,
    phase_norm,one_mul,norm_pow]
  calc
    _ ≤ ‖targetTerm a 46 j‖*(3*(h/(1+|(j:ℝ)| *h))*|(j:ℝ)|)^2 := by
      gcongr
      exact phase_difference hp j
    _ = 9*(‖targetTerm a 46 j‖*|(j:ℝ)|^2)*(h/(1+|(j:ℝ)| *h))^2 := by ring
    _ ≤ _ := by gcongr; exact jet_tail ha j

#print axioms jet_difference
end
end LongRunVariance.Symbol.Propagation
