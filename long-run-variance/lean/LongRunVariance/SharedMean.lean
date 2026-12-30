import LongRunVariance.SuffixMGF

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory ProbabilityTheory

def outside (K z : ℝ) := exp (-K)*(exp (1*z)+exp ((-1)*z))

lemma outside_large {K z : ℝ} (h : K ≤ |z|) : 1 ≤ outside K z := by
  have g : 1 ≤ exp (-K)*exp |z| := by
    rw [← exp_add,one_le_exp_iff]
    linarith
  apply g.trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rcases le_total 0 z with p|p
  · rw [abs_of_nonneg p,one_mul]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos p,neg_one_mul]
    exact le_add_of_nonneg_left (exp_pos _).le

lemma outside_mean (K : ℝ) :
    Integrable (outside K) (gaussianReal 0 1) ∧
    (∫ z, outside K z ∂gaussianReal 0 1) = 2*exp (-K+1/2) := by
  have g (t : ℝ) : Integrable (fun z => exp (t*z)) (gaussianReal 0 1) := by
    by_contra h
    have e := normal_exp 1 t
    rw [integral_undef h] at e
    exact (exp_pos _).ne e
  refine ⟨((g 1).add (g (-1))).const_mul _,?_⟩
  unfold outside
  rw [integral_const_mul,integral_add (g 1) (g (-1)),normal_exp,normal_exp,exp_add]
  norm_num
  <;> ring

theorem shared_mean {K A ε : ℝ} (ha : 0 ≤ A) (he : 0 ≤ ε) (f : ℝ → ℂ)
    (hi : Integrable f (gaussianReal 0 1)) (bd : ∀ z, ‖f z‖ ≤ A)
    (close : ∀ z, |z| ≤ K → ‖f z - 1‖ ≤ ε) :
    ‖(∫ z, f z ∂gaussianReal 0 1) - 1‖ ≤ ε + (A+1)*(2*exp (-K+1/2)) := by
  obtain ⟨i,e⟩ := outside_mean K
  have a := i.const_mul (A+1)
  have g (z) : ‖f z - 1‖ ≤ ε + (A+1)*outside K z := by
    rcases le_total |z| K with h|h
    · exact (close z h).trans (le_add_of_nonneg_right (by unfold outside; positivity))
    have p := norm_sub_le (f z) 1
    rw [norm_one] at p
    linarith [bd z, mul_le_mul_of_nonneg_left (outside_large h) (by positivity : 0 ≤ A+1)]
  have t := norm_integral_le_of_norm_le (f := fun z => f z - 1)
    ((integrable_const ε).add a) (ae_of_all _ g)
  simp only [Pi.add_apply] at t
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_add (integrable_const _) a,integral_const,probReal_univ,one_smul,integral_const_mul,e] at t
  exact t

#print axioms shared_mean
end
end LongRunVariance.Symbol.Propagation
