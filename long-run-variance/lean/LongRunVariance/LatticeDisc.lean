import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

def disc (w : ℂ) := (w-1)/(w+1)

lemma disc_den {w : ℂ} (h : 0 ≤ w.re) :
    1 ≤ ‖w+1‖ ∧ ‖w‖ ≤ ‖w+1‖ ∧ ‖w-1‖ ≤ ‖w+1‖ := by
  have a : 1 ≤ ‖w+1‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp [h]
  refine ⟨a,?_,?_⟩ <;>
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _) <;>
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.one_re,
      Complex.add_im,Complex.one_im,Complex.sub_re,Complex.sub_im] <;> nlinarith

lemma disc_nonzero {w : ℂ} (h : 0 ≤ w.re) : w+1 ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (disc_den h).1)

lemma disc_norm {w : ℂ} (h : 0 ≤ w.re) : ‖disc w‖ ≤ 1 := by
  rw [disc,norm_div,div_le_one (norm_pos_iff.mpr (disc_nonzero h))]
  exact (disc_den h).2.2

lemma disc_dist {w : ℂ} (h : 0 ≤ w.re) (hw : w ≠ 0) :
    ‖disc w - 1‖ ≤ 2/‖w‖ := by
  have e : disc w-1 = -2/(w+1) := by
    rw [disc,div_sub_one (disc_nonzero h)]
    ring
  rw [e,norm_div,norm_neg,Complex.norm_ofNat]
  exact div_le_div_of_nonneg_left (by norm_num) (norm_pos_iff.mpr hw) (disc_den h).2.1

lemma exp_right {w : ℂ} (h : |w.im| ≤ 1) : 0 ≤ (Complex.exp w).re := by
  rw [Complex.exp_re]
  apply mul_nonneg (exp_pos _).le
  apply le_trans _ one_sub_sq_div_two_le_cos
  nlinarith [sq_abs w.im,abs_nonneg w.im]

#print axioms disc_norm
#print axioms disc_dist
end
end LongRunVariance.Symbol.Propagation
