import LongRunVariance.AngleJet

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Set

lemma jet_right {m : ℕ} (hm : m ≤ 46) {t : ℝ} (h : 1 ≤ t) (u : t ≤ 2) :
    angleJet m t = 0 := by
  have g : EqOn (angleJet m) (fun _ => 0) (Ioo 1 2) := by
    intro x hx
    apply angleJet_off hm <;> rw [abs_of_pos (by linarith [hx.1] : 0 < x)]
    · exact hx.1
    · exact hx.2.trans_le two_le_pi
  apply g.closure (angleJet_cont m) continuous_const
  rw [closure_Ioo (by norm_num : (1:ℝ) ≠ 2)]
  exact ⟨h,u⟩

lemma jet_left {m : ℕ} (hm : m ≤ 46) {t : ℝ} (h : -2 ≤ t) (u : t ≤ -1) :
    angleJet m t = 0 := by
  have g : EqOn (angleJet m) (fun _ => 0) (Ioo (-2) (-1)) := by
    intro x hx
    apply angleJet_off hm <;> rw [abs_of_neg (by linarith [hx.2] : x < 0)] <;>
      linarith [hx.1,hx.2,two_le_pi]
  apply g.closure (angleJet_cont m) continuous_const
  rw [closure_Ioo (by norm_num : (-2:ℝ) ≠ -1)]
  exact ⟨h,u⟩

#print axioms jet_left
#print axioms jet_right
end
end LongRunVariance.Symbol.Propagation
