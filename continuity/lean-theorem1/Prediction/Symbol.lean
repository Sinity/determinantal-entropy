-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction.Distance
import Prediction.Torus

/-! A measurable symbol on the torus and its determinantal process on ℤ^d. The kernel is the Gram
    matrix of the characters in L² with weight f. The file follows `Past/Symbol.lean` and
    `Past/Line.lean` in `continuity/lean/remote-past` at commit 4694fc02, which treat d = 1. -/
noncomputable section
namespace Prediction
open MeasureTheory Finset UnitAddTorus
open Matrix hiding row
open scoped ComplexOrder ComplexConjugate InnerProductSpace

variable {d : ℕ}

/-- The Hilbert space of square integrable functions on the torus. -/
abbrev L2 (d : ℕ) := Lp ℂ 2 (volume : Measure (Torus d))

namespace Symbol

/-- The complementary symbol 1 - f. -/
def dual (s : Symbol d) : Symbol d where
  f t := 1 - s.f t
  meas := measurable_const.sub s.meas
  nonneg t := sub_nonneg.mpr (s.le_one t)
  le_one t := sub_le_self _ (s.nonneg t)

lemma dual_f (s : Symbol d) (t : Torus d) : s.dual.f t = 1 - s.f t := rfl

lemma dual_dual (s : Symbol d) : s.dual.dual = s := by
  cases s; simp [dual]

variable (s : Symbol d)

lemma memLp (g : C(Torus d, ℂ)) :
    MemLp (fun t => (√(s.f t) : ℂ) * g t) 2 (volume : Measure (Torus d)) := by
  refine MemLp.of_bound ?_ ‖g‖ (.of_forall fun t => ?_)
  · exact ((Complex.measurable_ofReal.comp s.meas.sqrt).mul
      g.continuous.measurable).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr (s.le_one t))).trans
      (g.norm_coe_le_norm t)

/-- Multiplication by √f, an isometry from the weighted space to L². -/
def emb : C(Torus d, ℂ) →ₗ[ℂ] L2 d where
  toFun g := (s.memLp g).toLp _
  map_add' g h := by
    rw [← MemLp.toLp_add]
    congr 1; funext t; simp [mul_add]
  map_smul' c g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    congr 1; funext t; simp [mul_left_comm]

lemma emb_ae (g : C(Torus d, ℂ)) : s.emb g =ᵐ[volume] fun t => (√(s.f t) : ℂ) * g t :=
  (s.memLp g).coeFn_toLp

lemma sqrt_mul (t : Torus d) : (√(s.f t) : ℂ) * √(s.f t) = s.f t := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (s.nonneg t)]

lemma inner_emb (g h : C(Torus d, ℂ)) :
    ⟪s.emb g, s.emb h⟫_ℂ = ∫ t, conj (g t) * h t * (s.f t : ℂ) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [s.emb_ae g, s.emb_ae h] with t a b
  rw [a, b, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← s.sqrt_mul]
  ring

lemma norm_emb (g : C(Torus d, ℂ)) : ‖s.emb g‖ ^ 2 = ∫ t, s.f t * ‖g t‖ ^ 2 := by
  have := s.inner_emb g g
  rw [inner_self_eq_norm_sq_to_K] at this
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  refine this.trans (integral_congr_ae (.of_forall fun t => ?_))
  change conj (g t) * g t * (s.f t : ℂ) = _
  rw [Complex.conj_mul', mul_comm]

lemma integrable_sq (g : C(Torus d, ℂ)) : Integrable (fun t => s.f t * ‖g t‖ ^ 2) := by
  refine ((s.memLp g).integrable_norm_pow two_ne_zero).congr (.of_forall fun t => ?_)
  simp only [norm_mul, Complex.norm_real, mul_pow]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (s.nonneg t)]

/-- The vector of the character e_i in the weighted space. -/
def vec (i : Site d) : L2 d := s.emb (mFourier i)

lemma kernel_inner (i j : Site d) : s.kernel i j = ⟪s.vec i, s.vec j⟫_ℂ := by
  rw [vec, vec, inner_emb, kernel, mFourierCoeff]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change _ • _ = conj (mFourier i t) * mFourier j t * (s.f t : ℂ)
  rw [neg_sub, sub_eq_neg_add, mFourier_add, mFourier_neg, smul_eq_mul]

lemma kernel_herm (i j : Site d) : conj (s.kernel j i) = s.kernel i j := by
  rw [kernel_inner, kernel_inner, inner_conj_symm]

lemma kernel_dual (i j : Site d) : s.dual.kernel i j = (if i = j then 1 else 0) - s.kernel i j := by
  have a : ∫ t : Torus d, mFourier (-(i - j)) t = if i = j then (1:ℂ) else 0 := by
    rw [int_char]; simp [sub_eq_zero, eq_comm]
  rw [← a, kernel, kernel, mFourierCoeff, mFourierCoeff, ← integral_sub (int_cont _)]
  · refine integral_congr_ae (.of_forall fun t => ?_)
    simp [dual, mul_sub]
  · refine Integrable.of_bound (C := 1) ?_ (.of_forall fun t => ?_)
    · exact ((mFourier (-(i - j))).continuous.measurable.mul
        (Complex.measurable_ofReal.comp s.meas)).aestronglyMeasurable
    · rw [smul_eq_mul, norm_mul, norm_char, one_mul, Complex.norm_real, Real.norm_of_nonneg (s.nonneg t)]
      exact s.le_one t

lemma emb_poly (c : Site d →₀ ℂ) : s.emb (poly c) = c.sum fun k a => a • s.vec k := by
  have : poly c = c.sum fun k a => a • mFourier k := by
    ext t
    simp [poly, trig, Finsupp.sum]
  rw [this, Finsupp.sum, map_sum]
  exact sum_congr rfl fun k _ => map_smul _ _ _

/-- The weighted characters are linearly independent unless f vanishes almost everywhere. -/
theorem emb_ne (h : ¬ s.f =ᵐ[volume] 0) {c : Site d →₀ ℂ} (hc : c ≠ 0) : s.emb (poly c) ≠ 0 := by
  intro z
  have z := congrArg (‖·‖ ^ 2) z
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at z
  rw [s.norm_emb] at z
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun t => mul_nonneg (s.nonneg t) (sq_nonneg _)) (s.integrable_sq _)).mp z
  refine h ?_
  filter_upwards [ae, trig_ne hc] with t a b
  simp only [Pi.zero_apply, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at a
  exact a.resolve_right b

theorem independent (h : ¬ s.f =ᵐ[volume] 0) (F : Finset (Site d)) :
    LinearIndependent ℂ fun i : F => s.vec i.1 := by
  have : LinearIndependent ℂ s.vec := by
    rw [linearIndependent_iff]
    intro c hc
    by_contra q
    refine s.emb_ne h q ?_
    rw [emb_poly]
    exact hc
  exact this.comp _ Subtype.val_injective

lemma gram (F : Finset (Site d)) : (of fun i j : F => s.kernel i.1 j.1) =
    Matrix.gram ℂ fun i : F => s.vec i.1 := by
  ext i j; exact s.kernel_inner i.1 j.1

lemma one_sub (F : Finset (Site d)) : 1 - (of fun i j : F => s.kernel i.1 j.1) =
    of fun i j : F => s.dual.kernel i.1 j.1 := by
  ext i j
  rw [Matrix.sub_apply, Matrix.one_apply, of_apply, of_apply, kernel_dual]
  simp only [Subtype.ext_iff]

/-- Every finite compression is a positive contraction. -/
theorem contr (F : Finset (Site d)) : Contr (of fun i j : F => s.kernel i.1 j.1) := by
  constructor
  · rw [gram]; exact Matrix.posSemidef_gram _ _
  · rw [one_sub, gram]; exact Matrix.posSemidef_gram _ _

/-- Each symbol has exactly one determinantal process. -/
theorem exists_unique : ∃! μ : Measure (Site d → Bool), IsDPP μ s.kernel := exists_dpp _ s.contr

lemma dual_ne (h1 : ¬ s.f =ᵐ[volume] 1) : ¬ s.dual.f =ᵐ[volume] 0 := fun q => h1 (by
  filter_upwards [q] with t ht
  have : 1 - s.f t = 0 := ht
  change s.f t = 1
  linarith)

lemma dual_ne' (h0 : ¬ s.f =ᵐ[volume] 0) : ¬ s.dual.f =ᵐ[volume] 1 := fun q => h0 (by
  filter_upwards [q] with t ht
  have : 1 - s.f t = 1 := ht
  change s.f t = 0
  linarith)

/-- Outside the two deterministic laws, all finite kernels are strict. -/
theorem strict {μ : Measure (Site d → Bool)} (h : IsDPP μ s.kernel) (h0 : ¬ s.f =ᵐ[volume] 0)
    (h1 : ¬ s.f =ᵐ[volume] 1) : Strict μ s.kernel where
  dpp := h
  herm := s.kernel_herm
  pos F := by rw [gram]; exact Matrix.posDef_gram_of_linearIndependent (s.independent h0 F)
  co F := by
    rw [one_sub, gram]
    exact Matrix.posDef_gram_of_linearIndependent (s.dual.independent (s.dual_ne h1) F)

end Symbol

/-! ### Stationarity and the complementary process -/

/-- Exchange zeros and ones. -/
def swap {V : Type} (ω : V → Bool) : V → Bool := fun i => !ω i

/-- Translation of a configuration. -/
def shift (a : Site d) (ω : Site d → Bool) : Site d → Bool := fun i => ω (i + a)

lemma meas_swap {V : Type} : Measurable (swap : (V → Bool) → V → Bool) :=
  Measurable.of_eval fun i => (measurable_of_finite _).comp (measurable_pi_apply i)

lemma meas_shift (a : Site d) : Measurable (shift a) :=
  Measurable.of_eval fun i => measurable_pi_apply (i + a)

lemma swap_swap {V : Type} (ω : V → Bool) : swap (swap ω) = ω := by funext i; simp [swap]

namespace Symbol
variable (s : Symbol d) {μ : Measure (Site d → Bool)}

/-- Exchanging zeros and ones gives the process with symbol 1 - f. -/
theorem swap_dpp (h : IsDPP μ s.kernel) : IsDPP (μ.map swap) s.dual.kernel := by
  have := h.prob
  refine ⟨inferInstance, fun S => ?_⟩
  have m : MeasurableSet {ω : Site d → Bool | ∀ i ∈ S, ω i = true} := meas_ones S
  rw [map_measureReal_apply meas_swap m]
  have e : swap ⁻¹' {ω : Site d → Bool | ∀ i ∈ S, ω i = true} = {ω | ∀ a : S, ω a.1 = false} := by
    ext ω; simp [swap]
  rw [e, family h (Subtype.val_injective (p := (· ∈ S))) fun _ => false, mass_det s.kernel_herm,
    ← s.one_sub]
  rfl

lemma kernel_shift (a i j : Site d) : s.kernel (i + a) (j + a) = s.kernel i j := by
  simp [kernel]

/-- The process is stationary. -/
theorem stationary (h : IsDPP μ s.kernel) (a : Site d) : μ.map (shift a) = μ := by
  have := h.prob
  refine s.exists_unique.unique ⟨inferInstance, fun S => ?_⟩ h
  have m : MeasurableSet {ω : Site d → Bool | ∀ i ∈ S, ω i = true} := meas_ones S
  rw [map_measureReal_apply (meas_shift a) m]
  have e : shift a ⁻¹' {ω : Site d → Bool | ∀ i ∈ S, ω i = true} =
      {ω | ∀ b : S, ω (b.1 + a) = true} := by
    ext ω; simp [shift]
  have inj : Function.Injective fun b : S => b.1 + a := fun b c q => Subtype.ext (by simpa using q)
  rw [e, family h inj fun _ => true, mass_det s.kernel_herm]
  congr 1
  ext b c
  simp [pattern, row, kernel_shift]

/-- P(X₀ = 1) = ∫ f. -/
lemma density (h : IsDPP μ s.kernel) : μ.real {ω | ω 0 = true} = ∫ t, s.f t := by
  apply Complex.ofReal_injective
  have := h.minors {0}
  rw [← integral_complex_ofReal]
  simpa [Symbol.kernel, mFourierCoeff, mFourier_zero, Matrix.det_unique] using this

end Symbol
end Prediction
