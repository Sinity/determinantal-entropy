import LongRunVariance.Mix

noncomputable section
namespace LongRunVariance.Symbol
open Real

lemma geometric_cost {R : ℝ} (hr : 0 < R) :
    (1-exp (-(1/(2*R))))⁻¹ ≤ 1+2*R := by
  have t : 0 < 1/(2*R) := by positivity
  have g : 0 < 1-exp (-(1/(2*R))) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [inv_le_iff_one_le_mul₀ g,exp_neg]
  have e := add_one_le_exp (1/(2*R))
  have h : 0 < exp (1/(2*R)) := exp_pos _
  field_simp
  field_simp at e
  nlinarith

/-- On the half-integer lattice the two tails pair exactly. -/
theorem step_exp {R C r : ℝ} {w : ℤ → ℝ} (hr : 0 < R) (hc : 0 ≤ C)
    (rate : r ≤ 1/(2*R)) (sym : ∀ i, w (-i-1) = w i)
    (tail : ∀ i, |w i| ≤ C * exp (-|step i|/R)) :
    ∃ a ≤ 2*C*(1+2*R), ExpBound w step r a := by
  let f (i : ℤ) := |w i| * exp (r*|step i|)
  let q := exp (-(1/(2*R)))
  have g := hasSum_geometric_of_lt_one (exp_pos (-(1/(2*R)))).le
    (exp_lt_one_iff.mpr (by have : 0 < 1/(2*R) := by positivity
                            linarith))
  have le (i : ℕ) : f i ≤ C * q ^ i := by
    refine (mul_le_mul_of_nonneg_right (tail i) (exp_pos _).le).trans ?_
    rw [mul_assoc,← exp_add,show q ^ i = exp ((i:ℝ) * -(1/(2*R))) from (exp_nat_mul _ _).symm]
    apply mul_le_mul_of_nonneg_left _ hc
    apply exp_le_exp.mpr
    simp only [step,Int.cast_natCast,abs_of_nonneg (show 0 ≤ (i:ℝ)+1/2 by positivity)]
    have m := mul_le_mul_of_nonneg_right rate (show 0 ≤ (i:ℝ)+1/2 by positivity)
    have t : 0 < 1/(2*R) := by positivity
    rw [show -((i:ℝ)+1/2)/R = -2*(i+1/2)*(1/(2*R)) by ring]
    linarith
  have nn (i : ℕ) : 0 ≤ f i := mul_nonneg (abs_nonneg _) (exp_pos _).le
  have s := Summable.of_nonneg_of_le nn le (g.mul_left C).summable
  have b := (s.tsum_le_tsum le (g.mul_left C).summable).trans
    ((g.mul_left C).tsum_eq.trans_le (mul_le_mul_of_nonneg_left (geometric_cost hr) hc))
  have eq (i : ℕ) : f (-(i+1 : ℤ)) = f i := by
    rw [show -(i+1 : ℤ) = -(i:ℤ)-1 by ring]
    unfold f
    rw [sym,show step (-(i:ℤ)-1) = -step i by simp [step]; ring,abs_neg]
  have z : HasSum f ((∑' i : ℕ, f i)+(∑' i : ℕ, f i)) :=
    s.hasSum.of_nat_of_neg_add_one (by simp_rw [eq]; exact s.hasSum)
  exact ⟨_,by linarith,z⟩

#print axioms step_exp
end LongRunVariance.Symbol
