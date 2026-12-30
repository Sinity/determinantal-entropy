import Campaign.Strip

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Complex Set MeasureTheory

theorem period_rectangle (f : ℂ → ℂ) (t : ℝ) (p : Function.Periodic f 1)
    (d : ∀ z : ℂ, |z.im| ≤ |t| → DifferentiableAt ℂ f z) :
    (∫ x : ℝ in 0..1, f x) = ∫ x : ℝ in 0..1, f (x+t*I) := by
  have h := Campaign.integral_period_shift (T := 1) (by simpa using p : Function.Periodic f ((1 : ℝ) : ℂ))
    0 0 t (fun z hz => d z (by simpa using Real.dist_left_le_of_mem_uIcc hz))
  simpa using h

#print axioms period_rectangle
end
end LongRunVariance.Symbol.Propagation
