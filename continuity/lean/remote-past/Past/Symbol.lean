-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Past.Distance
import Mathlib.Analysis.Polynomial.Basic

/-! A measurable symbol on the circle and its determinantal process on the integers. The kernel is
    the Gram matrix of the characters in L² with weight f. -/
noncomputable section
namespace Past
open MeasureTheory Finset
open AddCircle (haarAddCircle)
open Matrix hiding row
open scoped ComplexOrder ComplexConjugate InnerProductSpace

namespace Symbol

/-- The complementary symbol 1 - f. -/
def dual (s : Symbol) : Symbol where
  f t := 1 - s.f t
  meas := measurable_const.sub s.meas
  nonneg t := sub_nonneg.mpr (s.le_one t)
  le_one t := sub_le_self _ (s.nonneg t)

lemma dual_f (s : Symbol) (t : UnitAddCircle) : s.dual.f t = 1 - s.f t := rfl

lemma dual_dual (s : Symbol) : s.dual.dual = s := by
  cases s; simp [dual]

variable (s : Symbol)

lemma memLp (g : C(UnitAddCircle, ℂ)) :
    MemLp (fun t => (√(s.f t) : ℂ) * g t) 2 haarAddCircle := by
  refine MemLp.of_bound ?_ ‖g‖ (.of_forall fun t => ?_)
  · exact ((Complex.measurable_ofReal.comp s.meas.sqrt).mul
      g.continuous.measurable).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr (s.le_one t))).trans
      (g.norm_coe_le_norm t)

/-- Multiplication by √f, an isometry from the weighted space to L². -/
def emb : C(UnitAddCircle, ℂ) →ₗ[ℂ] Lp ℂ 2 (haarAddCircle (T := 1)) where
  toFun g := (s.memLp g).toLp _
  map_add' g h := by
    rw [← MemLp.toLp_add]
    congr 1; funext t; simp [mul_add]
  map_smul' c g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    congr 1; funext t; simp [mul_left_comm]

lemma inner_emb (g h : C(UnitAddCircle, ℂ)) :
    ⟪s.emb g, s.emb h⟫_ℂ = ∫ t, conj (g t) * h t * (s.f t : ℂ) ∂haarAddCircle := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(s.memLp g).coeFn_toLp, (s.memLp h).coeFn_toLp] with t a b
  change ⟪(s.memLp g).toLp _ t, (s.memLp h).toLp _ t⟫_ℂ = _
  rw [a, b, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have : (√(s.f t) : ℂ) * √(s.f t) = s.f t := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (s.nonneg t)]
  rw [← this]; ring

lemma norm_emb (g : C(UnitAddCircle, ℂ)) :
    ‖s.emb g‖ ^ 2 = ∫ t, s.f t * ‖g t‖ ^ 2 ∂haarAddCircle := by
  have := s.inner_emb g g
  rw [inner_self_eq_norm_sq_to_K] at this
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  refine this.trans (integral_congr_ae (.of_forall fun t => ?_))
  change conj (g t) * g t * (s.f t : ℂ) = _
  rw [Complex.conj_mul', mul_comm]

lemma integrable_sq (g : C(UnitAddCircle, ℂ)) :
    Integrable (fun t => s.f t * ‖g t‖ ^ 2) (haarAddCircle (T := 1)) := by
  refine ((s.memLp g).integrable_norm_pow two_ne_zero).congr (.of_forall fun t => ?_)
  simp only [norm_mul, Complex.norm_real, mul_pow]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (s.nonneg t)]

lemma kernel_inner (i j : ℤ) :
    s.kernel i j = ⟪s.emb (AddCircle.fourier i), s.emb (AddCircle.fourier j)⟫_ℂ := by
  rw [inner_emb, kernel, AddCircle.fourierCoeff]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change _ • _ = conj (AddCircle.fourier i t) * AddCircle.fourier j t * (s.f t : ℂ)
  rw [neg_sub, sub_eq_neg_add, AddCircle.fourier_add, AddCircle.fourier_neg, smul_eq_mul]

lemma kernel_herm (i j : ℤ) : conj (s.kernel j i) = s.kernel i j := by
  rw [kernel_inner, kernel_inner, inner_conj_symm]

lemma kernel_dual (i j : ℤ) : s.dual.kernel i j = (if i = j then 1 else 0) - s.kernel i j := by
  have a : AddCircle.fourierCoeff (fun _ : UnitAddCircle => (1:ℂ)) (i - j) = if i = j then 1 else 0 := by
    have := AddCircle.fourierCoeff_fourier (T := 1) 0
    have e : (fun _ : UnitAddCircle => (1:ℂ)) = AddCircle.fourier 0 := by funext t; simp
    rw [e, this, Pi.single_apply]
    simp [sub_eq_zero]
  rw [← a, kernel, kernel, AddCircle.fourierCoeff, AddCircle.fourierCoeff, AddCircle.fourierCoeff, ← integral_sub]
  · refine integral_congr_ae (.of_forall fun t => ?_)
    simp [dual, mul_sub]
  · refine Integrable.of_bound (by fun_prop) 1 (.of_forall fun t => ?_)
    simp
  · refine Integrable.of_bound (C := 1) ?_ (.of_forall fun t => ?_)
    · exact ((AddCircle.fourier (-(i - j))).continuous.measurable.mul
        (Complex.measurable_ofReal.comp s.meas)).aestronglyMeasurable
    · simp only [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (s.nonneg t)]
      simpa using s.le_one t

end Symbol

lemma char_pow (k : ℕ) (t : UnitAddCircle) :
    AddCircle.fourier 1 t ^ k = AddCircle.fourier (k:ℤ) t := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, AddCircle.fourier_add]

/-- A nonzero polynomial has finitely many zeros on the circle. -/
theorem finite_roots {Q : Polynomial ℂ} (hQ : Q ≠ 0) :
    {t : UnitAddCircle | Q.eval (AddCircle.fourier 1 t) = 0}.Finite := by
  have inj : Function.Injective fun t : UnitAddCircle => AddCircle.fourier 1 t := by
    intro a b e
    simp only [AddCircle.fourier_one] at e
    exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext e)
  refine ((Q.roots.toFinset.finite_toSet).preimage inj.injOn).subset fun t ht => ?_
  simpa [hQ] using ht

/-- A nonzero trigonometric polynomial has finitely many zeros. -/
theorem finite_zeros (F : Finset ℤ) (c : ℤ → ℂ) {n : ℤ} (hn : n ∈ F) (h0 : c n ≠ 0) :
    {t : UnitAddCircle | ∑ m ∈ F, c m * AddCircle.fourier m t = 0}.Finite := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ m ∈ F, 0 ≤ m + N := by
    refine ⟨∑ m ∈ F, m.natAbs, fun m hm => ?_⟩
    have : m.natAbs ≤ ∑ m ∈ F, m.natAbs :=
      single_le_sum (f := fun m : ℤ => m.natAbs) (fun _ _ => Nat.zero_le _) hm
    omega
  let Q : Polynomial ℂ := ∑ m ∈ F, Polynomial.monomial (m + N).toNat (c m)
  have q0 : Q ≠ 0 := by
    intro q
    have := congrArg (fun R : Polynomial ℂ => R.coeff (n + N).toNat) q
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
    rw [sum_eq_single n, Finsupp.single_eq_same] at this
    · exact h0 this
    · intro m hm hmn
      refine Finsupp.single_eq_of_ne fun e => hmn ?_
      have := hN m hm; have := hN n hn
      omega
    · exact fun q => absurd hn q
  refine (finite_roots q0).subset fun t ht => ?_
  have e : ∑ m ∈ F, c m * AddCircle.fourier 1 t ^ (m + N).toNat =
      (∑ m ∈ F, c m * AddCircle.fourier m t) * AddCircle.fourier (N:ℤ) t := by
    rw [sum_mul]
    refine sum_congr rfl fun m hm => ?_
    rw [char_pow, Int.toNat_of_nonneg (hN m hm), AddCircle.fourier_add, mul_assoc]
  simp only [Set.mem_ofPred_eq, Q, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [e, show ∑ m ∈ F, c m * AddCircle.fourier m t = 0 from ht, zero_mul]

namespace Symbol
variable (s : Symbol)

/-- The weighted characters are linearly independent unless f vanishes almost everywhere. -/
theorem independent (h : ¬ s.f =ᵐ[haarAddCircle] 0) (F : Finset ℤ) :
    LinearIndependent ℂ fun i : F => s.emb (AddCircle.fourier i.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  let c : ℤ → ℂ := fun m => if hm : m ∈ F then g ⟨m, hm⟩ else 0
  have fin := finite_zeros F c i.2 (by simpa [c] using hi)
  have e : ∑ i : F, g i • s.emb (AddCircle.fourier i.1) =
      s.emb (∑ m ∈ F, c m • AddCircle.fourier m) := by
    rw [map_sum, ← sum_coe_sort F]
    refine sum_congr rfl fun a _ => ?_
    simp [c]
  have z := s.norm_emb (∑ m ∈ F, c m • AddCircle.fourier m)
  rw [← e, hg, norm_zero, zero_pow two_ne_zero] at z
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun t => mul_nonneg (s.nonneg t) (sq_nonneg _)) ?_).mp z.symm
  · refine h ?_
    have nz : ∀ᵐ t ∂(haarAddCircle (T := 1)), ∑ m ∈ F, c m * AddCircle.fourier m t ≠ 0 :=
      ae_iff.mpr (by simpa using fin.measure_zero _)
    filter_upwards [ae, nz] with t a b
    simp only [Pi.zero_apply, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at a
    refine a.resolve_right fun q => b ?_
    simpa using q
  · exact s.integrable_sq _

lemma gram (F : Finset ℤ) : (of fun i j : F => s.kernel i.1 j.1) =
    Matrix.gram ℂ fun i : F => s.emb (AddCircle.fourier i.1) := by
  ext i j; exact s.kernel_inner i.1 j.1

lemma one_sub (F : Finset ℤ) : 1 - (of fun i j : F => s.kernel i.1 j.1) =
    of fun i j : F => s.dual.kernel i.1 j.1 := by
  ext i j
  rw [Matrix.sub_apply, Matrix.one_apply, of_apply, of_apply, kernel_dual]
  simp only [Subtype.ext_iff]

/-- Every finite compression is a positive contraction. -/
theorem contr (F : Finset ℤ) : Contr (of fun i j : F => s.kernel i.1 j.1) := by
  constructor
  · rw [gram]; exact Matrix.posSemidef_gram _ _
  · rw [one_sub, gram]; exact Matrix.posSemidef_gram _ _

/-- Each symbol has exactly one determinantal process. -/
theorem exists_unique : ∃! μ : Measure (ℤ → Bool), IsDPP μ s.kernel := exists_dpp _ s.contr

/-- Outside the two deterministic laws, all finite kernels are strict. -/
theorem strict {μ : Measure (ℤ → Bool)} (h : IsDPP μ s.kernel) (h0 : ¬ s.f =ᵐ[haarAddCircle] 0)
    (h1 : ¬ s.f =ᵐ[haarAddCircle] 1) : Strict μ s.kernel where
  dpp := h
  herm := s.kernel_herm
  pos F := by rw [gram]; exact Matrix.posDef_gram_of_linearIndependent (s.independent h0 F)
  co F := by
    rw [one_sub, gram]
    refine Matrix.posDef_gram_of_linearIndependent (s.dual.independent (fun q => h1 ?_) F)
    filter_upwards [q] with t ht
    have : 1 - s.f t = 0 := ht
    change s.f t = 1
    linarith

end Symbol
end Past
