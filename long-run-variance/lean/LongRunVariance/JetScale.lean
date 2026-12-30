import LongRunVariance.JetPeriod

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Set

def baseValue (t : ℝ) := (angleJet 0 t).re

theorem base_range (t : ℝ) : 0 ≤ baseValue t ∧ baseValue t ≤ 1 := by
  rw [baseValue,angleJet_start]
  have a : (0:ℝ) < 1/24 := by norm_num
  have g := density_nonneg a (angle t+angle t)
  rw [density_double a,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at g
  exact ⟨nonneg_of_mul_nonneg_right g (atom_mass_pos a),
    (Complex.re_le_norm _).trans (((targetWave _).norm_coe_le_norm _).trans (target_norm a))⟩

lemma jet_closed_off {m : ℕ} (hm : m ≤ 46) {t : ℝ} (h : 1 ≤ |t|) (u : |t| ≤ π) :
    angleJet m t = 0 := by
  rcases le_total 0 t with e|e
  · rw [abs_of_nonneg e] at h u
    have g : EqOn (angleJet m) (fun _ => 0) (Ioo 1 π) := by
      intro y hy
      apply angleJet_off hm <;> rw [abs_of_pos (by linarith [hy.1] : 0 < y)]
      · exact hy.1
      · exact hy.2
    apply g.closure (angleJet_cont m) continuous_const
    rw [closure_Ioo (by linarith [two_le_pi] : (1:ℝ) ≠ π)]
    exact ⟨h,u⟩
  · rw [abs_of_nonpos e] at h u
    have g : EqOn (angleJet m) (fun _ => 0) (Ioo (-π) (-1)) := by
      intro y hy
      apply angleJet_off hm <;> rw [abs_of_neg (by linarith [hy.2] : y < 0)] <;>
        linarith [hy.1,hy.2]
    apply g.closure (angleJet_cont m) continuous_const
    rw [closure_Ioo (by linarith [two_le_pi] : -π ≠ -1)]
    exact ⟨by linarith,by linarith⟩

#print axioms base_range
#print axioms jet_closed_off
end
end LongRunVariance.Symbol.Propagation
