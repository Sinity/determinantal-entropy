import Mathlib.Analysis.Complex.CauchyIntegral

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Complex Set MeasureTheory

theorem period_rectangle (f : ℂ → ℂ) (t : ℝ) (p : Function.Periodic f 1)
    (d : ∀ z : ℂ, |z.im| ≤ |t| → DifferentiableAt ℂ f z) :
    (∫ x : ℝ in 0..1, f x) = ∫ x : ℝ in 0..1, f (x+t*I) := by
  let w : ℂ := 1+t*I
  have a : w.re = 1 := by simp [w]
  have b : w.im = t := by simp [w]
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f 0 w (by
    intro z hz
    have e : z.im ∈ uIcc (0:ℂ).im w.im := hz.2
    rw [zero_im,b] at e
    exact (d z (by simpa using Real.dist_left_le_of_mem_uIcc e)).differentiableWithinAt)
  have e (y : ℝ) : f (1+y*I) = f (y*I) := by rw [add_comm,p]
  simp only [zero_re,zero_im,a,b,ofReal_zero,zero_mul,add_zero,zero_add,ofReal_one,e,
    add_sub_cancel_right] at h
  exact sub_eq_zero.mp h

#print axioms period_rectangle
end
end LongRunVariance.Symbol.Propagation
