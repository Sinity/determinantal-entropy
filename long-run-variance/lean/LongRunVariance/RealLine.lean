import LongRunVariance.SymbolWave

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory
open scoped ComplexConjugate

lemma line_even {R : ℝ} (n : ℕ) (x : ℝ) :
    symbolLine n R 0 (-x) = symbolLine n R 0 x := by
  simp only [symbolLine,Complex.ofReal_zero,zero_mul,sub_zero,Complex.ofReal_neg,mul_neg,
    symbol_even]

lemma line_real {R : ℝ} (n : ℕ) (x : ℝ) :
    conj (symbolLine n R 0 x) = symbolLine n R 0 x := by
  simp only [symbolLine,Complex.ofReal_zero,zero_mul,sub_zero,symbol_conj,map_mul,
    Complex.conj_ofReal,map_ofNat]

lemma line_anti {R : ℝ} (hr : 1 ≤ R) (n : ℕ) (x : ℝ) :
    symbolLine n R 0 (x+1/2) = -symbolLine n R 0 x := by
  simp only [symbolLine,Complex.ofReal_zero,zero_mul,sub_zero,Complex.ofReal_add]
  rw [show (4:ℂ)*π*((x:ℂ)+((1/2:ℝ):ℂ)) = 4*π*x+2*π by push_cast; ring,symbol_anti hr]

lemma coeff_reflect (f : Wave) (h : ∀ x, f (-x) = f x) (j : ℤ) :
    coeff (-j) f = coeff j f := by
  change AddCircle.fourierCoeff f (-j) = AddCircle.fourierCoeff f j
  rw [AddCircle.fourierCoeff,AddCircle.fourierCoeff,← integral_neg_eq_self
    (fun x => AddCircle.fourier (- -j) x • f x) (μ := AddCircle.haarAddCircle)]
  simp only [h,neg_neg,AddCircle.fourier_apply,smul_neg,neg_smul]

lemma coeff_conj (f : Wave) (h : ∀ x, conj (f x) = f x) (j : ℤ) :
    conj (coeff j f) = coeff (-j) f := by
  change conj (AddCircle.fourierCoeff f j) = AddCircle.fourierCoeff f (-j)
  rw [AddCircle.fourierCoeff,AddCircle.fourierCoeff,← integral_conj]
  simp only [smul_eq_mul,map_mul,h,← AddCircle.fourier_neg]

#print axioms coeff_reflect
#print axioms coeff_conj
end
end LongRunVariance.Symbol.Propagation
