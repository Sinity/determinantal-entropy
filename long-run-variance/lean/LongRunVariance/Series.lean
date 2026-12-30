import Mathlib.Analysis.Fourier.AddCircle

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open AddCircle MeasureTheory ContinuousMap

abbrev Wave := C(AddCircle (1:ℝ), ℂ)

def series (a : ℤ → ℂ) : Wave := ∑' i : ℤ, a i • AddCircle.fourier i

lemma series_sum {a : ℤ → ℂ} (ha : Summable a) :
    HasSum (fun i : ℤ => a i • AddCircle.fourier i) (series a) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simp_rw [norm_smul,AddCircle.fourier_norm,mul_one]
  exact ha.norm

def coeff (j : ℤ) : Wave →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun f : Wave => AddCircle.fourierCoeff f j
       map_add' := by
         intro f g
         exact congrFun (AddCircle.fourierCoeff_add (f.continuous.integrable_of_hasCompactSupport
           (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
           (HasCompactSupport.of_compactSpace _))) j
       map_smul' := fun c f => AddCircle.fourierCoeff_const_smul f c j } : Wave →ₗ[ℂ] ℂ)
    1 (by
      intro f
      change ‖AddCircle.fourierCoeff f j‖ ≤ 1 * ‖f‖
      rw [one_mul,AddCircle.fourierCoeff]
      have h : ∀ᵐ x ∂haarAddCircle, ‖AddCircle.fourier (-j) x • f x‖ ≤ ‖f‖ := by
        apply ae_of_all
        intro x
        rw [norm_smul,AddCircle.fourier_apply,Circle.norm_coe,one_mul]
        exact f.norm_coe_le_norm x
      simpa using norm_integral_le_of_norm_le_const h)

lemma coeff_series {a : ℤ → ℂ} (ha : Summable a) (j : ℤ) :
    coeff j (series a) = a j := by
  have g := (coeff j).hasSum (series_sum ha)
  have e (i : ℤ) : coeff j (a i • AddCircle.fourier i) = if i = j then a j else 0 := by
    rw [map_smul]
    change a i • AddCircle.fourierCoeff (T := (1:ℝ)) (AddCircle.fourier i) j = _
    rw [AddCircle.fourierCoeff_fourier]
    by_cases h : i = j
    · subst i; simp
    · simp [h,Ne.symm h]
  simp_rw [e] at g
  exact g.unique (hasSum_ite_eq _ _)

lemma parseval_wave (f : Wave) :
    HasSum (fun i => ‖coeff i f‖^2) (∫ x, ‖f x‖^2 ∂haarAddCircle) := by
  have g := AddCircle.hasSum_sq_fourierCoeff (toLp (E := ℂ) 2 haarAddCircle ℂ f)
  simp_rw [AddCircle.fourierCoeff_toLp] at g
  convert g using 1 <;> try rfl
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toAEEqFun haarAddCircle f] with x hx
  simp [hx]

#print axioms coeff_series
#print axioms parseval_wave
end
end LongRunVariance.Symbol.Propagation
