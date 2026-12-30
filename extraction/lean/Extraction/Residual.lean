import Extraction.Cluster
import Extraction.Marginal

noncomputable section
namespace Extraction
open MeasureTheory Matrix Finset
variable {m n : ℕ}

lemma links_bound (a : Tuple m) (b : Tuple n) :
    |links a b| ≤ (∏ i, (1+|a i|)^n) * ∏ j, (1+|b j|)^m := by
  simp only [links,Finset.abs_prod]
  calc
    _ ≤ ∏ i, ∏ j, ((1+|a i|)*(1+|b j|)) := by
      refine prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => abs_nonneg _) fun i _ =>
        prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
      exact (abs_sub _ _).trans (by nlinarith [mul_nonneg (abs_nonneg (a i)) (abs_nonneg (b j))])
    _ = _ := by simp [prod_mul_distrib,prod_pow]

lemma residual_bound (w : ℝ → ℝ) (a : Tuple m) (b : Tuple n) :
    ‖residual w a b‖ ≤ (∏ i, tailWeight (2*n) w (a i)) *
      ∏ j, tailWeight (2*(m+n-1)) w (b j) := by
  rw [residual,norm_mul,norm_mul,norm_pow,Real.norm_eq_abs (links a b),
    Real.norm_eq_abs (∏ i, w (a i)),Finset.abs_prod]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (density_bound w b) (pow_le_pow_left₀ (abs_nonneg _) (links_bound a b) 2)
      (sq_nonneg _) (prod_nonneg fun _ _ => by positivity))
    (prod_nonneg fun _ _ => abs_nonneg _)) ?_
  have e : (∏ j, tailWeight (2*(m+n-1)) w (b j)) =
      (∏ j, (1+|b j|)^(2*(n-1)) * |w (b j)|) * (∏ j, (1+|b j|)^m)^2 := by
    rw [← prod_pow,← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    rw [tailWeight,← pow_mul,show 2*(m+n-1) = 2*(n-1)+m*2 by have := j.isLt; omega,pow_add]
    ring
  have f : (∏ i, tailWeight (2*n) w (a i)) =
      (∏ i, (1+|a i|)^n)^2 * ∏ i, |w (a i)| := by
    simp only [tailWeight,prod_mul_distrib,← prod_pow,← pow_mul,Nat.mul_comm n 2]
  rw [e,f,mul_pow]
  exact le_of_eq (by ring)

lemma residual_pos (w : ℝ → ℝ) {a : Tuple m} {b : Tuple n}
    (hw : ∀ i, 0 < w (a i)) (hb : ∀ j, 0 < w (b j))
    (hi : Function.Injective b) (hs : ∀ i j, b j ≠ a i) : 0 < residual w a b := by
  have g : links a b ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hs i j)
  exact mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero (det_vandermonde_ne_zero_iff.mpr hi))
    (prod_pos fun j _ => hb j)) (sq_pos_of_ne_zero g)) (prod_pos fun i _ => hw i)

#print axioms residual_bound
#print axioms residual_pos
end Extraction
