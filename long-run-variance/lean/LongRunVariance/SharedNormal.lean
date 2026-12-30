import LongRunVariance.Normal

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory ProbabilityTheory

def endpointTransform (f : ℤ → ℂ) (a : ℤ → ℝ) (u z : ℝ) :=
  ∑' i, (f i * (exp (-u*a i):ℂ)) * phase (z*a i)

def interaction (f g : ℤ → ℂ) (a b : ℤ → ℝ) (u : ℝ) (p : ℤ × ℤ) :=
  f p.1*g p.2*(exp (-u*(a p.1+b p.2)-(a p.1+b p.2)^2/2):ℂ)

lemma phase_add (x y : ℝ) : phase (x+y) = phase x*phase y := by
  rw [phase,phase,phase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem shared_normal (f g : ℤ → ℂ) (a b : ℤ → ℝ) (u : ℝ)
    (hf : Summable (fun i => f i*(exp (-u*a i):ℂ)))
    (hg : Summable (fun j => g j*(exp (-u*b j):ℂ))) :
    (∑' p, interaction f g a b u p) =
      ∫ z, endpointTransform f a u z * endpointTransform g b u z ∂gaussianReal 0 1 := by
  let w (p : ℤ × ℤ) := (f p.1*(exp (-u*a p.1):ℂ)) * (g p.2*(exp (-u*b p.2):ℂ))
  let F (p : ℤ × ℤ) (z : ℝ) := w p * phase (z*(a p.1+b p.2))
  have sw := summable_mul_of_summable_norm hf.norm hg.norm
  change Summable w at sw
  have n (p z) : ‖F p z‖ = ‖w p‖ := by simp [F,phase_norm]
  have hi (p) : Integrable (F p) (gaussianReal 0 1) := by
    refine (integrable_const (‖w p‖)).mono' ?_ (ae_of_all _ fun z => (n p z).le)
    apply Continuous.aestronglyMeasurable
    unfold F phase
    fun_prop
  have hs : Summable (fun p => ∫ z, ‖F p z‖ ∂gaussianReal 0 1) := by
    simp_rw [n,integral_const,probReal_univ,one_smul]
    exact sw.norm
  have e (z) : endpointTransform f a u z * endpointTransform g b u z = ∑' p, F p z := by
    have s : Summable (fun p => F p z) :=
      Summable.of_norm_bounded sw.norm fun p => (n p z).le
    rw [s.tsum_prod,endpointTransform,endpointTransform,← tsum_mul_right]
    apply tsum_congr
    intro i
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    simp only [F,w,mul_add,phase_add]
    ring
  simp_rw [e]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  apply tsum_congr
  intro p
  unfold F
  rw [integral_const_mul,normal_phase]
  simp only [interaction,w,NNReal.coe_one,neg_mul,one_mul,sub_eq_add_neg,exp_add,mul_add,neg_add,
    Complex.ofReal_mul]
  ring

#print axioms shared_normal
end
end LongRunVariance.Symbol.Propagation
