import Entropy.Tiling
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Fourier coefficients of a measurable symbol with values in [0,1]. -/
noncomputable section
namespace Entropy
open Finset MeasureTheory UnitAddTorus
open Matrix hiding row
open scoped ComplexOrder ComplexConjugate
variable {k : ℕ}

/-- Normalized Haar measure on the circle, the convention of `UnitAddTorus.mFourierCoeff`. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- A measurable function on the torus with values in [0,1]. -/
structure Symbol (k : ℕ) where
  f : UnitAddTorus (Fin k) → ℝ
  meas : Measurable f
  nonneg : ∀ t, 0 ≤ f t
  le_one : ∀ t, f t ≤ 1

/-- The coefficient ∫ f(t) exp(-2πi u·t) dt. -/
def Symbol.coeff (s : Symbol k) (u : Fin k → ℤ) : ℂ := mFourierCoeff (fun t => (s.f t : ℂ)) u

/-- The complementary symbol. -/
def Symbol.compl (s : Symbol k) : Symbol k where
  f t := 1 - s.f t
  meas := measurable_const.sub s.meas
  nonneg t := sub_nonneg.mpr (s.le_one t)
  le_one t := sub_le_self _ (s.nonneg t)

lemma Symbol.memLp (s : Symbol k) (p : ENNReal) :
    MemLp (fun t => (s.f t : ℂ)) p (volume : Measure (UnitAddTorus (Fin k))) := by
  refine MemLp.of_bound (Complex.measurable_ofReal.comp s.meas).aestronglyMeasurable 1
    (.of_forall fun t => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (s.nonneg t)]
  exact s.le_one t

lemma Symbol.integrable (s : Symbol k) {g : UnitAddTorus (Fin k) → ℂ} (hg : Continuous g) :
    Integrable (fun t => g t * (s.f t : ℂ)) (volume : Measure (UnitAddTorus (Fin k))) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact (memLp_one_iff_integrable.mp (s.memLp 1)).bdd_mul (c := C) hg.aestronglyMeasurable
    (.of_forall fun t => hC t (Set.mem_univ t))

/-- Parseval. -/
theorem Symbol.hasSum (s : Symbol k) : HasSum (fun u => ‖s.coeff u‖ ^ 2)
    (∫ t, s.f t ^ 2 ∂(volume : Measure (UnitAddTorus (Fin k)))) := by
  have h := hasSum_sq_mFourierCoeff ((s.memLp 2).toLp _)
  have e (u : Fin k → ℤ) : mFourierCoeff ((s.memLp 2).toLp _) u = s.coeff u := by
    refine integral_congr_ae ?_
    filter_upwards [(s.memLp 2).coeFn_toLp] with t ht
    rw [ht]
  have i : ∫ t, ‖(s.memLp 2).toLp _ t‖ ^ 2 ∂(volume : Measure (UnitAddTorus (Fin k))) =
      ∫ t, s.f t ^ 2 ∂(volume : Measure (UnitAddTorus (Fin k))) := by
    refine integral_congr_ae ?_
    filter_upwards [(s.memLp 2).coeFn_toLp] with t ht
    rw [ht, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [e] at h
  rwa [i] at h

lemma coeff_one (u : Fin k → ℤ) :
    mFourierCoeff (fun _ : UnitAddTorus (Fin k) => (1:ℂ)) u = if u = 0 then 1 else 0 := by
  have h := mFourierBasis_repr (mFourierLp (d := Fin k) 2 0) u
  have r : mFourierBasis.repr (mFourierLp (d := Fin k) 2 0) u = if u = 0 then 1 else 0 := by
    rw [← coe_mFourierBasis, HilbertBasis.repr_self]
    simp [lp.single_apply, Pi.single_apply, eq_comm]
  rw [r] at h
  rw [h]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mFourierLp (d := Fin k) 2 0] with t ht
  rw [ht, mFourier_zero]; rfl

lemma Symbol.coeff_compl (s : Symbol k) (u : Fin k → ℤ) :
    s.compl.coeff u = (if u = 0 then 1 else 0) - s.coeff u := by
  rw [← coeff_one]
  unfold Symbol.coeff mFourierCoeff
  rw [← integral_sub]
  · refine integral_congr_ae (.of_forall fun t => ?_)
    simp [Symbol.compl, mul_sub]
  · have : Integrable (fun t => mFourier (-u) t) (volume : Measure (UnitAddTorus (Fin k))) := by
      refine MeasureTheory.Integrable.of_bound
        (map_continuous (mFourier (-u))).aestronglyMeasurable 1 (.of_forall fun t => ?_)
      exact ((mFourier (-u)).norm_coe_le_norm t).trans mFourier_norm.le
    simpa using this
  · exact s.integrable (map_continuous (mFourier (-u)))

/-- The quadratic form is the integral of |∑ v_j e_j|² against the symbol. -/
lemma Symbol.quad (s : Symbol k) (F : Finset (Fin k → ℤ)) (v : F → ℂ) :
    star v ⬝ᵥ (toep s.coeff F *ᵥ v) =
      ((∫ t, s.f t * ‖∑ j : F, v j * mFourier j.1 t‖ ^ 2
        ∂(volume : Measure (UnitAddTorus (Fin k))) : ℝ) : ℂ) := by
  have hi (i j : F) : Integrable (fun t => star (v i) * v j *
      (mFourier (-(i.1 - j.1)) t * (s.f t : ℂ))) (volume : Measure (UnitAddTorus (Fin k))) :=
    (s.integrable (map_continuous (mFourier (-(i.1 - j.1))))).const_mul _
  calc
    _ = ∑ i, ∑ j, ∫ t, star (v i) * v j * (mFourier (-(i.1 - j.1)) t * (s.f t : ℂ))
        ∂(volume : Measure (UnitAddTorus (Fin k))) := by
      simp only [dotProduct, mulVec, mul_sum, Pi.star_apply]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
      change _ * (s.coeff _ * _) = _
      unfold Symbol.coeff mFourierCoeff
      simp only [smul_eq_mul]; ring
    _ = ∫ t, ∑ i, ∑ j, star (v i) * v j * (mFourier (-(i.1 - j.1)) t * (s.f t : ℂ))
        ∂(volume : Measure (UnitAddTorus (Fin k))) := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
      exact sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hi i j).symm
    _ = _ := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]
      rw [← Complex.conj_mul', map_sum, sum_mul, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [neg_sub, sub_eq_neg_add, mFourier_add, mFourier_neg, map_mul]
      change conj (v i) * _ * _ = _
      ring

lemma Symbol.pos (s : Symbol k) (F : Finset (Fin k → ℤ)) : (toep s.coeff F).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    change conj (s.coeff (j.1 - i.1)) = s.coeff (i.1 - j.1)
    unfold Symbol.coeff mFourierCoeff
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]
    rw [← mFourier_neg, neg_neg, neg_sub]
  · rw [s.quad]
    have : 0 ≤ ∫ t, s.f t * ‖∑ j : F, v j * mFourier j.1 t‖ ^ 2
        ∂(volume : Measure (UnitAddTorus (Fin k))) :=
      integral_nonneg fun t => mul_nonneg (s.nonneg t) (by positivity)
    exact_mod_cast this

/-- Every finite compression is a positive contraction. -/
theorem Symbol.contr (s : Symbol k) (F : Finset (Fin k → ℤ)) : Contr (toep s.coeff F) := by
  refine ⟨s.pos F, ?_⟩
  have : 1 - toep s.coeff F = toep s.compl.coeff F := by
    ext i j
    rw [Matrix.sub_apply, Matrix.one_apply]
    simp only [toep, of_apply, s.coeff_compl, sub_eq_zero, Subtype.ext_iff]
  rw [this]; exact s.compl.pos F

end Entropy
