import LongRunVariance.Series

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open AddCircle MeasureTheory ContinuousMap

def convolve (a b : ℤ → ℂ) (j : ℤ) := ∑' i, a i*b (j-i)

lemma coeff_shift (f : Wave) (i j : ℤ) :
    coeff j (AddCircle.fourier i * f) = coeff (j-i) f := by
  change AddCircle.fourierCoeff (⇑((AddCircle.fourier i : Wave) * f)) j = AddCircle.fourierCoeff f (j-i)
  rw [AddCircle.fourierCoeff,AddCircle.fourierCoeff]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [ContinuousMap.mul_apply]
  rw [smul_eq_mul,smul_eq_mul,← mul_assoc,← AddCircle.fourier_add,
    show -j+i = -(j-i) by omega]

lemma coeff_convolve {a b : ℤ → ℂ} (ha : Summable a) (hb : Summable b) (j : ℤ) :
    coeff j (series a * series b) = convolve a b j := by
  have g := (coeff j).hasSum ((series_sum ha).mul_right (series b))
  simp_rw [smul_mul_assoc,map_smul,coeff_shift,coeff_series hb,smul_eq_mul] at g
  exact g.tsum_eq.symm

def energy (a : ℤ → ℂ) := ∑' i, ‖a i‖^2

lemma series_energy {a : ℤ → ℂ} (ha : Summable a) :
    HasSum (fun i => ‖a i‖^2) (∫ x, ‖series a x‖^2 ∂haarAddCircle) := by
  simpa only [coeff_series ha] using parseval_wave (series a)

theorem convolve_energy {a b : ℤ → ℂ} (ha : Summable a) (hb : Summable b)
    {C : ℝ} (bound : ∀ t, ‖series a t‖ ≤ C) :
    energy (convolve a b) ≤ C^2 * energy b := by
  have h := parseval_wave (series a * series b)
  simp_rw [coeff_convolve ha hb] at h
  rw [energy,h.tsum_eq,energy,(series_energy hb).tsum_eq,← integral_const_mul]
  apply integral_mono
  · exact (by fun_prop : Continuous (fun x => ‖(series a * series b) x‖^2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (by fun_prop : Continuous (fun x => C^2 * ‖series b x‖^2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro x
  simp only [ContinuousMap.mul_apply]
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (bound x) _) (sq_nonneg _)

#print axioms coeff_convolve
#print axioms convolve_energy
end
end LongRunVariance.Symbol.Propagation
