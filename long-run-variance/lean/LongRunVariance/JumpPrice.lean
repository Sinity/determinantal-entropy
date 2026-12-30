import LongRunVariance.HalfBroad

noncomputable section
namespace LongRunVariance.Symbol
open Real Finset

def halfDistance (i : ℤ) := |(i:ℝ)/2|

lemma old_jump {T : ℝ} (ht : 1 ≤ T) (i j : ℤ) :
    halfBroad T i ≤ halfBroad T j * exp (halfDistance (i-j)/T) := by
  have tp : 0 < T := by linarith
  have a := smooth_compare ((i:ℝ)/2/T) ((j:ℝ)/2/T)
  rw [← sub_div,← sub_div,← Int.cast_sub,abs_div _ T,abs_of_pos tp] at a
  exact (div_le_div_of_nonneg_right a (Z_pos ht).le).trans_eq (by unfold halfBroad halfDistance; ring)

lemma new_jump {T η : ℝ} (ht : 1 ≤ T) (he : 0 < η) (i : ℤ) :
    1-η ≤ (η*halfBroad T i) * exp (log (T/(η*smallC)) + halfDistance i/T) := by
  have tp : 0 < T := by linarith
  have cp := smallC_pos
  rw [exp_add,exp_log (by positivity)]
  apply le_trans (b := η*(smallC/T*exp (-|(i:ℝ)/2|/T)) *
    (T/(η*smallC)*exp (halfDistance i/T)))
  · rw [neg_div,exp_neg]
    unfold halfDistance
    field_simp
    <;> nlinarith
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (halfBroad_lower ht _) he.le)
      (by positivity)

theorem jump_price {m q : ℕ} {T η : ℝ} (ht : 1 ≤ T) (he : 0 < η) (hu : η ≤ 1)
    (old changed : Fin m → ℤ) (added : Fin q → ℤ) :
    (∏ i, η*halfBroad T (old i)) * (1-η)^q ≤
    (∏ i, η*halfBroad T (changed i)) * (∏ i, η*halfBroad T (added i)) *
      exp (q*log (T/(η*smallC)) +
        ((∑ i, halfDistance (old i-changed i)) + ∑ i, halfDistance (added i))/T) := by
  have a : (∏ i, η*halfBroad T (old i)) ≤
      ∏ i, (η*halfBroad T (changed i))*exp (halfDistance (old i-changed i)/T) := by
    refine prod_le_prod₀ (fun _ _ => (mul_pos he (halfBroad_pos ht _)).le) fun i _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (old_jump ht _ _) he.le
  have b : (1-η)^q ≤
        ∏ i, (η*halfBroad T (added i))*exp (log (T/(η*smallC)) + halfDistance (added i)/T) := by
      convert prod_le_prod₀ (s := (univ : Finset (Fin q))) (fun _ _ => sub_nonneg.mpr hu)
        (fun i _ => new_jump ht he (added i)) using 1
      simp
  apply (mul_le_mul a b (pow_nonneg (sub_nonneg.mpr hu) _) (prod_nonneg fun _ _ =>
    (mul_pos (mul_pos he (halfBroad_pos ht _)) (exp_pos _)).le)).trans_eq
  simp only [prod_mul_distrib,← Real.exp_sum]
  rw [
    mul_mul_mul_comm,← exp_add,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_div,← sum_div]
  ring_nf

#print axioms jump_price
end LongRunVariance.Symbol
