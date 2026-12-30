import LongRunVariance.DrawLower
import LongRunVariance.TargetSupport

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Set MeasureTheory

def outerArc (s δ : ℝ) := turn '' Icc (s+δ) (s-δ+2*π)

lemma outside_window (s : ℝ) {δ : ℝ} (hd : 0 < δ) : turn s ∉ outerArc s δ := by
  rintro ⟨x,⟨a,b⟩,e⟩
  have g : |x-s| < 2*π := by rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
  have h := turn_injective g e
  linarith

lemma period_mean (f : Wave) (l : ℝ) :
    (∫ t in l..l+2*π, (f (turn t)).re) = 2*π*(coeff 0 f).re := by
  have q : ∀ t : ℝ, turn t = ((t*(2*π)⁻¹:ℝ) : Torus) := by
    intro t; rw [turn,div_eq_mul_inv]
  let g (t : ℝ) := f (t : Torus)
  have hc : Continuous g := by unfold g; fun_prop
  have h : coeff 0 f = ∫ t in l*(2*π)⁻¹..l*(2*π)⁻¹+1, g t := by
    change AddCircle.fourierCoeff f 0 = _
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (l*(2*π)⁻¹)]
    simp [g]
  rw [h]
  have r := Complex.reCLM.intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) (l*(2*π)⁻¹) (l*(2*π)⁻¹+1))
  simp_rw [q]
  rw [intervalIntegral.integral_comp_mul_right (fun x : ℝ => (g x).re) (by positivity : (2*π)⁻¹ ≠ 0),
    inv_inv,smul_eq_mul,add_mul,mul_inv_cancel₀ (by positivity : 2*π ≠ 0)]
  exact congrArg (2*π * ·) r

lemma window_mean (f : Wave) (s : ℝ) {δ : ℝ} (hd : δ ≤ π)
    (h : ∀ x ∈ outerArc s δ, f x = 0) :
    localMass f s δ = 2*π*(coeff 0 f).re := by
  let g (u : ℝ) := (f (turn u)).re
  have c : Continuous g := by unfold g; fun_prop
  have e : (∫ t in s+δ..s-δ+2*π, g t) = 0 := by
    have q : (∫ t in s+δ..s-δ+2*π, g t) = ∫ _ in s+δ..s-δ+2*π, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : s+δ ≤ s-δ+2*π)] at ht
      unfold g
      rw [h _ ⟨t,ht,rfl⟩,Complex.zero_re]
    simp [q]
  rw [← period_mean f (s-δ)]
  change (∫ t in s-δ..s+δ, g t) = ∫ t in s-δ..s-δ+2*π, g t
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (s-δ) (s+δ))
    (c.intervalIntegrable (s+δ) (s-δ+2*π)),e,add_zero]

#print axioms window_mean
end
end LongRunVariance.Symbol.Propagation
