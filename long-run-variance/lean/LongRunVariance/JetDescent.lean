import LongRunVariance.JetEndpoints
import Mathlib.Analysis.Calculus.MeanValue

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Set

lemma near_edge {t : ℝ} (ht : |t| ≤ 1) {m : ℕ} (hm : m ≤ 46) :
    ∃ x, angleJet m x = 0 ∧ ‖t-x‖ = 1-|t| ∧
      ∀ y ∈ uIcc x t, |t| ≤ |y| ∧ |y| ≤ 1 := by
  rcases le_total 0 t with e|e
  · rw [abs_of_nonneg e] at ht ⊢
    refine ⟨1,jet_right hm le_rfl (by norm_num),?_,?_⟩
    · rw [Real.norm_eq_abs,abs_of_nonpos (by linarith : t-1 ≤ 0)]; ring
    · rw [uIcc_of_ge ht]
      intro y hy
      rw [abs_of_nonneg (e.trans hy.1)]
      exact hy
  · rw [abs_of_nonpos e] at ht ⊢
    have a : -1 ≤ t := by linarith
    refine ⟨-1,jet_left hm (by norm_num) le_rfl,?_,?_⟩
    · rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ t- -1)]; ring
    · rw [uIcc_of_le a]
      intro y hy
      rw [abs_of_nonpos (hy.2.trans e)]
      exact ⟨neg_le_neg hy.2,by linarith [hy.1]⟩

lemma jet_descent {m k : ℕ} (hm : m < 46) {C : ℝ} (hc : 0 ≤ C)
    (ih : ∀ t : ℝ, |t| ≤ 1 → ‖angleJet (m+1) t‖ ≤ C*(1-|t|)^k)
    (t : ℝ) (ht : |t| ≤ 1) : ‖angleJet m t‖ ≤ C*(1-|t|)^(k+1) := by
  obtain ⟨x,hx,dist,h⟩ := near_edge ht hm.le
  have b (y : ℝ) (hy : y ∈ uIcc x t) :
      ‖(1/(4*π):ℝ) • angleJet (m+1) y‖ ≤ C*(1-|t|)^k := by
    obtain ⟨a,u⟩ := h y hy
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/(4*π))]
    have p : 1/(4*π) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [two_le_pi])
    apply (mul_le_of_le_one_left (norm_nonneg _) p).trans
    apply (ih y u).trans
    gcongr
  have g := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (angleJet_deriv hm y).hasDerivWithinAt) b (convex_uIcc x t)
    left_mem_uIcc right_mem_uIcc
  rw [hx,sub_zero,dist,mul_assoc,← pow_succ] at g
  exact g

#print axioms jet_descent
end
end LongRunVariance.Symbol.Propagation
