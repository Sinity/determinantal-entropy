-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction.Statement
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Trigonometric polynomials on the torus. A nonzero one vanishes only on a null set, and an
    integrable function with vanishing Fourier coefficients is zero almost everywhere. -/
noncomputable section
namespace Prediction
open MeasureTheory Finset UnitAddTorus Filter Topology
open scoped ComplexConjugate

scoped instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

scoped instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

/-! ### Algebra of trigonometric polynomials -/

lemma trig_eq (c : Site d →₀ ℂ) {F : Finset (Site d)} (h : c.support ⊆ F) (t : Torus d) :
    trig c t = ∑ k ∈ F, c k * mFourier k t :=
  Finsupp.sum_of_support_subset _ h _ fun _ _ => zero_mul _

@[simp] lemma trig_zero (t : Torus d) : trig (0 : Site d →₀ ℂ) t = 0 := Finsupp.sum_zero_index

lemma trig_add (c e : Site d →₀ ℂ) (t : Torus d) : trig (c + e) t = trig c t + trig e t :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

lemma trig_smul (a : ℂ) (c : Site d →₀ ℂ) (t : Torus d) : trig (a • c) t = a * trig c t := by
  rw [trig, Finsupp.sum_smul_index' fun _ => zero_mul _, trig, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by rw [smul_eq_mul, mul_assoc]

@[simp] lemma trig_single (k : Site d) (a : ℂ) (t : Torus d) :
    trig (Finsupp.single k a) t = a * mFourier k t := Finsupp.sum_single_index (zero_mul _)

lemma trig_sub (c e : Site d →₀ ℂ) (t : Torus d) : trig (c - e) t = trig c t - trig e t := by
  have : c - e = c + (-1 : ℂ) • e := by simp [sub_eq_add_neg]
  rw [this, trig_add, trig_smul]; ring

lemma trig_cont (c : Site d →₀ ℂ) : Continuous (trig c) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (mFourier k).continuous

/-- A trigonometric polynomial as a continuous function. -/
def poly (c : Site d →₀ ℂ) : C(Torus d, ℂ) := ⟨trig c, trig_cont c⟩

lemma trig_bound (c : Site d →₀ ℂ) (t : Torus d) : ‖trig c t‖ ≤ ‖poly c‖ :=
  (poly c).norm_coe_le_norm t

lemma norm_char (k : Site d) (t : Torus d) : ‖mFourier k t‖ = 1 := by
  simp [mFourier, AddCircle.fourier_apply]

/-- The coefficients of the product of two trigonometric polynomials. -/
def conv (c e : Site d →₀ ℂ) : Site d →₀ ℂ :=
  c.sum fun k a => e.sum fun l b => Finsupp.single (k + l) (a * b)

lemma trig_finset {ι : Type*} (S : Finset ι) (c : ι → Site d →₀ ℂ) (t : Torus d) :
    trig (∑ i ∈ S, c i) t = ∑ i ∈ S, trig (c i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [sum_insert hi, sum_insert hi, trig_add, ih]

lemma trig_conv (c e : Site d →₀ ℂ) (t : Torus d) : trig (conv c e) t = trig c t * trig e t := by
  simp only [conv, Finsupp.sum, trig_finset, trig_single]
  rw [trig, trig, Finsupp.sum, Finsupp.sum, sum_mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [mFourier_add]; ring

lemma conv_support {c e : Site d →₀ ℂ} {m : Site d} (h : conv c e m ≠ 0) :
    ∃ k ∈ c.support, ∃ l ∈ e.support, k + l = m := by
  classical
  simp only [conv, Finsupp.sum, sum_apply] at h
  obtain ⟨k, hk, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨l, hl, h⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨k, hk, l, hl, ?_⟩
  by_contra q
  exact h (Finsupp.single_eq_of_ne fun e => q e.symm)

/-! ### Fourier coefficients -/

lemma int_char (k : Site d) : ∫ t, mFourier k t = if k = 0 then (1:ℂ) else 0 := by
  have := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin d))) 0 k
  simp only [ContinuousMap.inner_toLp, mFourier_zero] at this
  simpa [eq_comm] using this

lemma int_cont (g : C(Torus d, ℂ)) : Integrable g (volume : Measure (Torus d)) :=
  Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖ (.of_forall g.norm_coe_le_norm)

/-- Fourier coefficients of a trigonometric polynomial. -/
lemma coeff_trig (c : Site d →₀ ℂ) (k : Site d) : ∫ t, mFourier (-k) t * trig c t = c k := by
  classical
  have e (t : Torus d) : mFourier (-k) t * trig c t = ∑ l ∈ c.support, c l * mFourier (l - k) t := by
    rw [trig, Finsupp.sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [sub_eq_neg_add, mFourier_add]; ring
  simp only [e]
  rw [integral_finsetSum _ fun l _ => (int_cont (mFourier (l - k))).const_mul (c l)]
  simp only [integral_const_mul, int_char, sub_eq_zero, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

lemma trig_injective {c e : Site d →₀ ℂ} (h : trig c =ᵐ[volume] trig e) : c = e := by
  ext k
  rw [← coeff_trig c, ← coeff_trig e]
  refine integral_congr_ae ?_
  filter_upwards [h] with t ht
  rw [ht]

/-- A trigonometric polynomial is the zero function only if its coefficients vanish. -/
theorem trig_zero_iff {c : Site d →₀ ℂ} : (∀ t, trig c t = 0) ↔ c = 0 :=
  ⟨fun h => trig_injective (.of_forall fun t => by rw [h, trig_zero]), fun h t => by rw [h, trig_zero]⟩

/-- The measure in the statement is the product of the Haar probability measures of the circles. -/
theorem volume_eq : (volume : Measure (Torus d)) = Measure.pi fun _ => AddCircle.haarAddCircle := rfl

/-- An integrable function on the torus is determined by its Fourier coefficients. -/
theorem ae_zero_of_coeff {φ : Torus d → ℂ} (hφ : Integrable φ volume)
    (h : ∀ k : Site d, ∫ t, mFourier k t * φ t = 0) : φ =ᵐ[volume] 0 := by
  have mul (g : C(Torus d, ℂ)) : Integrable (fun t => g t * φ t) volume :=
    hφ.bdd_mul g.continuous.aestronglyMeasurable (.of_forall g.norm_coe_le_norm)
  let L : C(Torus d, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun g => ∫ t, g t * φ t
      map_add' := fun g h => by
        rw [← integral_add (mul g) (mul h)]
        exact integral_congr_ae (.of_forall fun t => by simp [add_mul])
      map_smul' := fun a g => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun t => by simp [mul_assoc]) }
    (∫ t, ‖φ t‖) fun g => by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [mul_comm, ← integral_const_mul]
      refine integral_mono (mul g).norm (hφ.norm.const_mul _) fun t => ?_
      dsimp only
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm t) (norm_nonneg _)
  have all (g : C(Torus d, ℂ)) : ∫ t, g t * φ t = 0 := by
    have sub : (Submodule.span ℂ (Set.range (mFourier (d := Fin d)))).topologicalClosure ≤
        LinearMap.ker (L : C(Torus d, ℂ) →ₗ[ℂ] ℂ) := by
      refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact h k
    rw [span_mFourier_closure_eq_top] at sub
    exact sub (x := g) trivial
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hφ fun F hF => ?_
  let g (n : ℕ) : C(Torus d, ℂ) := ⟨fun t => ((hF.apprSeq n t : ℝ) : ℂ), by fun_prop⟩
  have lim : Tendsto (fun n => ∫ t, g n t * φ t) atTop (𝓝 (∫ t, F.indicator φ t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖φ t‖)
      (fun n => (mul (g n)).aestronglyMeasurable) hφ.norm (fun n => .of_forall fun t => ?_)
      (.of_forall fun t => ?_)
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      have := HasOuterApproxClosed.apprSeq_apply_le_one hF n t
      simpa [g] using this
    · have a := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF)) t
      have b := (((Complex.continuous_ofReal.comp NNReal.continuous_coe).tendsto _).comp a).mul_const (φ t)
      have e : F.indicator φ t = (Complex.ofReal ∘ NNReal.toReal) (F.indicator (fun _ => 1) t) * φ t := by
        by_cases ht : t ∈ F <;> simp [ht]
      rw [e]
      exact b
  simp only [all] at lim
  rw [← integral_indicator hF.measurableSet]
  exact (tendsto_nhds_unique lim tendsto_const_nhds)

/-! ### Zeros of trigonometric polynomials

The next two statements on the circle are from `Past/Symbol.lean` in `continuity/lean/remote-past` at
commit 4694fc02. -/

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

/-- A trigonometric sum on the circle with distinct frequencies and a nonzero coefficient has finitely
    many zeros. -/
theorem finite_zeros {ι : Type*} (F : Finset ι) (c : ι → ℂ) (m : ι → ℤ) (hm : Set.InjOn m F) {n : ι}
    (hn : n ∈ F) (h0 : c n ≠ 0) :
    {t : UnitAddCircle | ∑ i ∈ F, c i * AddCircle.fourier (m i) t = 0}.Finite := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i ∈ F, 0 ≤ m i + N := by
    refine ⟨∑ i ∈ F, (m i).natAbs, fun i hi => ?_⟩
    have : (m i).natAbs ≤ ∑ i ∈ F, (m i).natAbs :=
      single_le_sum (f := fun i => (m i).natAbs) (fun _ _ => Nat.zero_le _) hi
    omega
  let Q : Polynomial ℂ := ∑ i ∈ F, Polynomial.monomial (m i + N).toNat (c i)
  have q0 : Q ≠ 0 := by
    intro q
    have := congrArg (fun R : Polynomial ℂ => R.coeff (m n + N).toNat) q
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at this
    rw [sum_eq_single n, Finsupp.single_eq_same] at this
    · exact h0 this
    · intro i hi hin
      refine Finsupp.single_eq_of_ne fun e => hin (hm hi hn ?_)
      have := hN i hi; have := hN n hn
      omega
    · exact fun q => absurd hn q
  refine (finite_roots q0).subset fun t ht => ?_
  have e : ∑ i ∈ F, c i * AddCircle.fourier 1 t ^ (m i + N).toNat =
      (∑ i ∈ F, c i * AddCircle.fourier (m i) t) * AddCircle.fourier (N:ℤ) t := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [char_pow, Int.toNat_of_nonneg (hN i hi), AddCircle.fourier_add, mul_assoc]
  simp only [Set.mem_ofPred_eq, Q, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [e, show ∑ i ∈ F, c i * AddCircle.fourier (m i) t = 0 from ht, zero_mul]

/-- Finitely many sites have distinct images under some homomorphism to the integers. -/
lemma exists_direction (F : Finset (Site d)) :
    ∃ m : Fin d → ℤ, Set.InjOn (fun k : Site d => ∑ i, k i * m i) F := by
  classical
  let v (p : {p : F × F // p.1 ≠ p.2}) : Fin d → ℚ := fun i => (p.1.1.1 i : ℚ) - p.1.2.1 i
  have hv (p) : v p ≠ 0 := by
    intro q
    refine p.2 (Subtype.ext (funext fun i => ?_))
    have := congrFun q i
    simp only [v, Pi.zero_apply, sub_eq_zero] at this
    exact_mod_cast this
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) v hv
  let a (i : Fin d) : ℚ := g (Pi.single i 1)
  let D : ℕ := ∏ i, (a i).den
  have hD : (D : ℚ) ≠ 0 := by
    simp only [D, ne_eq, Nat.cast_eq_zero, prod_eq_zero_iff, not_exists, not_and]
    exact fun i _ => (a i).den_ne_zero
  have int (i : Fin d) : ∃ m : ℤ, (m : ℚ) = a i * D := by
    refine ⟨(a i).num * ∏ j ∈ univ.erase i, ((a j).den : ℤ), ?_⟩
    simp only [D]
    rw [← mul_prod_erase univ (fun j => (a j).den) (mem_univ i)]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  choose m hm using int
  refine ⟨m, fun k hk l hl e => ?_⟩
  by_contra q
  refine hg ⟨(⟨k, hk⟩, ⟨l, hl⟩), fun r => q (congrArg Subtype.val r)⟩ ?_
  have ex (w : Fin d → ℚ) : g w = ∑ i, w i * a i := by
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    have : Pi.single i (w i) = w i • (Pi.single i 1 : Fin d → ℚ) := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul]
  rw [ex]
  have e' : (∑ i, (k i : ℚ) * m i) = ∑ i, (l i : ℚ) * m i := by exact_mod_cast e
  refine (mul_eq_zero.mp (?_ : _ * (D:ℚ) = 0)).resolve_right hD
  rw [sum_mul]
  simp only [v, sub_mul, sum_sub_distrib, mul_assoc, ← hm]
  rw [e', sub_self]

/-- A nonzero trigonometric polynomial is nonzero almost everywhere. -/
theorem trig_ne {c : Site d →₀ ℂ} (hc : c ≠ 0) : ∀ᵐ t : Torus d, trig c t ≠ 0 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, c n ≠ 0 := by
    by_contra! q
    exact hc (Finsupp.ext q)
  obtain ⟨m, hm⟩ := exists_direction c.support
  let φ (x : UnitAddCircle) : Torus d := fun i => m i • x
  have φc : Continuous φ := by fun_prop
  have shift (k : Site d) (t : Torus d) (x : UnitAddCircle) :
      mFourier k (t + φ x) = mFourier k t * AddCircle.fourier (∑ i, k i * m i) x := by
    have a : AddCircle.fourier (∑ i, k i * m i) x = ∏ i, AddCircle.fourier (k i * m i) x := by
      induction (univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp
      | insert i S hi ih => rw [sum_insert hi, prod_insert hi, AddCircle.fourier_add, ih]
    rw [a]
    simp only [mFourier, ContinuousMap.coe_mk, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [φ, AddCircle.fourier_apply, Pi.add_apply, smul_add, AddCircle.toCircle_add,
      mul_smul, Circle.coe_mul]
  let Z : Set (Torus d) := {t | trig c t = 0}
  have mZ : MeasurableSet Z := (isClosed_eq (trig_cont c) continuous_const).measurableSet
  suffices volume Z = 0 by
    rw [ae_iff]
    simpa [Z] using this
  have fin (t : Torus d) : volume {x : UnitAddCircle | t + φ x ∈ Z} = 0 := by
    have := finite_zeros c.support (fun k => c k * mFourier k t) (fun k => ∑ i, k i * m i) hm
      (Finsupp.mem_support_iff.mpr hn)
      (mul_ne_zero hn (norm_ne_zero_iff.mp (by rw [norm_char]; exact one_ne_zero)))
    refine (this.subset fun x hx => ?_).measure_zero _
    have hx : trig c (t + φ x) = 0 := hx
    simp only [trig, Finsupp.sum, shift, ← mul_assoc] at hx
    exact hx
  have mj : Measurable fun p : Torus d × UnitAddCircle => Z.indicator (1 : Torus d → ENNReal) (p.1 + φ p.2) :=
    (measurable_one.indicator mZ).comp (by fun_prop)
  calc
    volume Z = ∫⁻ _ : UnitAddCircle, volume Z := by simp
    _ = ∫⁻ x : UnitAddCircle, ∫⁻ t : Torus d, Z.indicator 1 (t + φ x) := by
      refine lintegral_congr fun x => ?_
      rw [lintegral_add_right_eq_self (μ := (volume : Measure (Torus d))) (Z.indicator 1) (φ x),
        lintegral_indicator_one mZ]
    _ = ∫⁻ t : Torus d, ∫⁻ x : UnitAddCircle, Z.indicator 1 (t + φ x) :=
      lintegral_lintegral_swap (f := fun x t => Z.indicator (1 : Torus d → ENNReal) (t + φ x))
        (mj.comp measurable_swap).aemeasurable
    _ = 0 := by
      refine (lintegral_congr fun t => ?_).trans lintegral_zero
      have m1 : MeasurableSet {x : UnitAddCircle | t + φ x ∈ Z} := (by fun_prop : Measurable fun x => t + φ x) mZ
      rw [← fin t, ← lintegral_indicator_one m1]
      rfl

end Prediction
