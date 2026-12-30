import LongRunVariance.SharedNormal
import LongRunVariance.SharedMean

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory ProbabilityTheory

lemma endpoint_continuous {f : ℤ → ℂ} {a : ℤ → ℝ} {u : ℝ}
    (hf : Summable (fun i => f i*(exp (-u*a i):ℂ))) :
    Continuous (endpointTransform f a u) := by
  unfold endpointTransform
  apply continuous_tsum _ hf.norm
  · intro i z
    simp only [norm_mul,phase_norm,mul_one,le_refl]
  · intro i
    unfold phase
    fun_prop

theorem pair_mean {K A B ε δ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g)
    (bf : ∀ z, ‖f z‖ ≤ A) (bg : ∀ z, ‖g z‖ ≤ B)
    (cf : ∀ z, |z| ≤ K → ‖f z - 1‖ ≤ ε)
    (cg : ∀ z, |z| ≤ K → ‖g z - 1‖ ≤ δ) :
    ‖(∫ z, f z * g z ∂gaussianReal 0 1) - 1‖ ≤
      ε*B+δ + (A*B+1)*(2*exp (-K+1/2)) := by
  have bd (z) : ‖f z*g z‖ ≤ A*B :=
    (norm_mul _ _).le.trans (mul_le_mul (bf z) (bg z) (norm_nonneg _) ha)
  have hi : Integrable (fun z => f z*g z) (gaussianReal 0 1) :=
    (integrable_const (A*B)).mono' (hf.mul hg).aestronglyMeasurable (ae_of_all _ bd)
  apply shared_mean (by positivity) (by positivity) _ hi bd
  intro z h
  rw [show f z*g z-1 = (f z-1)*g z+(g z-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (mul_le_mul (cf z h) (bg z) (norm_nonneg _) he) (cg z h)

#print axioms pair_mean
end
end LongRunVariance.Symbol.Propagation
