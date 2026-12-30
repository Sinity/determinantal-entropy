import LongRunVariance.PathProductTilt
import LongRunVariance.Suffix

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L C : ℝ} {A : ℤ → ℝ}

theorem empty_replacement (hr : 1 ≤ R) (hn : 0 ≤ N) (hl : 0 < L) (hc : 0 ≤ C)
    (strip : Strip (onOdd A) R C) (s : Fin (n+1) → ℤ)
    (h : ∀ i, |tilt (pathScore N L s) i| ≤ 1/(4*R)) :
    ‖(emptyKernel A N L s:ℂ) - propagate (pointMass 0)
      (List.ofFn (pathLayers (by linarith : 0 < R) hn strip L s h true)) (ending s)‖ ≤
      62208*C^(n+1)*(n+1:ℝ)*N*R^4/L^3 * exp (-|(ending s:ℝ)/2|/(4*R)) := by
  let xs (i) : Controlled R := ⟨pathArrival N L s i,h i⟩
  have g := quadratic_run hr hn hl hc strip (List.ofFn xs) (ending s)
  rw [← empty_propagation (by linarith : 0 < R) hn strip L s h]
  simpa only [List.map_ofFn,List.length_ofFn,Nat.cast_succ,Function.comp_def,xs,pathLayers] using! g

theorem fixed_lower (hr : 1 ≤ R) (hn : 0 ≤ N) (hl : 0 < L) (hc : 0 ≤ C)
    (strip : Strip (onOdd A) R C) (s : Fin (n+1) → ℤ)
    (good : ∀ i, |suffixScore N L (observed s) i| ≤ 2*(1/(100*R)))
    {B D : ℝ} (rate : 62208*C^(n+1)*(n+1:ℝ)*N*R^4/L^3 ≤ D/R^8)
    (fourier : ∀ h : ∀ i, |tilt (pathScore N L s) i| ≤ 1/(4*R),
      -(B/R^8*exp (-|(ending s:ℝ)/2|/(4*R))) ≤
        (propagate (pointMass 0) (List.ofFn (pathLayers (by linarith : 0 < R)
          hn strip L s h true)) (ending s)).re) :
    -((B+D)/R^8*exp (-|(ending s:ℝ)/2|/(4*R))) ≤ emptyKernel A N L s := by
  have h := path_control (by linarith : 0 < R) N L s good
  have g := empty_replacement hr hn hl hc strip s h
  have le := (Complex.abs_re_le_norm _).trans (g.trans (mul_le_mul_of_nonneg_right rate
    (exp_pos _).le))
  rw [Complex.sub_re,Complex.ofReal_re] at le
  rw [add_div,add_mul]
  linarith [(abs_le.mp le).1,fourier h]

#print axioms fixed_lower
end
end LongRunVariance.Symbol.Propagation
