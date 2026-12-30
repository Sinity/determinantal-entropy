import LongRunVariance.PairMean
import LongRunVariance.RetainedMean

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory ProbabilityTheory

theorem mixed_mean {K A B ε δ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (f g : ℤ → ℂ) (a b : ℤ → ℝ) (x u : ℝ)
    (sf : Summable (fun i => f i*(exp (-u*a i):ℂ)))
    (sg : Summable (fun i => g i*(exp (-u*b i):ℂ)))
    (bf : ∀ z, ‖endpointTransform f a u z‖ ≤ A)
    (bg : ∀ z, ‖endpointTransform g b u z‖ ≤ B)
    (cf : ∀ z, |z| ≤ K → ‖endpointTransform f a u z - 1‖ ≤ ε)
    (cg : ∀ z, |z| ≤ K → ‖endpointTransform g b u z - 1‖ ≤ δ) :
    ‖(∑' p, mixedTerm x (fun i j => a i+b j) f g p u) - (weightAt x u:ℂ)‖ ≤
      (ε*B+δ+(A*B+1)*(2*exp (-K+1/2)))*weightAt x u := by
  have e : (∑' p, mixedTerm x (fun i j => a i+b j) f g p u) =
      (∑' p, interaction f g a b u p)*(weightAt x u:ℂ) := by
    rw [← tsum_mul_right]
    apply tsum_congr
    intro p
    simp only [mixedTerm,interaction,weightAt,shiftedBump,Complex.ofReal_div,Complex.ofReal_mul]
    ring
  rw [e,shared_normal f g a b u sf sg,← sub_one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (weightAt_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (pair_mean ha hb he hd _ _ (endpoint_continuous sf)
    (endpoint_continuous sg) bf bg cf cg) (weightAt_nonneg _ _)

#print axioms mixed_mean
end
end LongRunVariance.Symbol.Propagation
