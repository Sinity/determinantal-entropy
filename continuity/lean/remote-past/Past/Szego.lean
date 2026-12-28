-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Past.Mean
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Szegő's infimum: the squared distance of 1 from the characters of negative frequency in L² with
    weight f is the geometric mean of f. No positivity or integrability of log f is assumed. -/
noncomputable section
namespace Past
open MeasureTheory Filter Topology Finset
open AddCircle (haarAddCircle)
open scoped ComplexConjugate Pointwise

/-- Trigonometric polynomials with negative frequencies only. -/
def before : Submodule ℂ C(UnitAddCircle, ℂ) := .span ℂ (AddCircle.fourier '' Set.Iio 0)

lemma char_before {m : ℤ} (h : m < 0) : AddCircle.fourier m ∈ before :=
  Submodule.subset_span ⟨m, h, rfl⟩

lemma before_mul {p q : C(UnitAddCircle, ℂ)} (hp : p ∈ before) (hq : q ∈ before) :
    p * q ∈ before := by
  have : before * before ≤ before := by
    rw [before, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨m, hm, rfl⟩, _, ⟨n, hn, rfl⟩, rfl⟩
    have : AddCircle.fourier m * AddCircle.fourier n = AddCircle.fourier (T := 1) (m + n) := by
      ext t; simp
    change AddCircle.fourier m * AddCircle.fourier n ∈ _
    rw [this]
    exact Submodule.subset_span ⟨m + n, by simp at hm hn ⊢; omega, rfl⟩
  exact this (Submodule.mul_mem_mul hp hq)

lemma before_pow {p : C(UnitAddCircle, ℂ)} (hp : p ∈ before) (k : ℕ) : p ^ (k + 1) ∈ before := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ]; exact before_mul ih hp

/-- The conjugate of such a polynomial is an ordinary polynomial in e₁ without constant term. -/
lemma before_poly {p : C(UnitAddCircle, ℂ)} (hp : p ∈ before) :
    ∃ Q : Polynomial ℂ, Q.coeff 0 = 0 ∧ ∀ t, conj (p t) = Q.eval (AddCircle.fourier 1 t) := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨m, hm, rfl⟩ := h
    have hm : m < 0 := hm
    refine ⟨Polynomial.X ^ (-m).toNat, ?_, fun t => ?_⟩
    · rw [Polynomial.coeff_X_pow, ite_eq_right]; omega
    · rw [Polynomial.eval_pow, Polynomial.eval_X, char_pow, Int.toNat_of_nonneg (by omega),
        AddCircle.fourier_neg]
  | zero => exact ⟨0, by simp, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨P, P0, hP⟩ := hp
    obtain ⟨Q, Q0, hQ⟩ := hq
    exact ⟨P + Q, by simp [P0, Q0], fun t => by simp [hP, hQ]⟩
  | smul c p _ hp =>
    obtain ⟨P, P0, hP⟩ := hp
    exact ⟨Polynomial.C (conj c) * P, by simp [P0], fun t => by simp [hP]⟩

lemma volume_haar : (volume : Measure UnitAddCircle) = haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]; simp

/-- log |Q| on the circle, transferred from Mathlib's Mahler measure. -/
lemma log_poly (Q : Polynomial ℂ) :
    Integrable (fun t : UnitAddCircle => Real.log ‖Q.eval (AddCircle.fourier 1 t)‖) haarAddCircle ∧
    ∫ t, Real.log ‖Q.eval (AddCircle.fourier (T := 1) 1 t)‖ ∂haarAddCircle = Q.logMahlerMeasure := by
  have e (x : ℝ) : AddCircle.fourier (T := 1) 1 (x : UnitAddCircle) = circleMap 0 1 (2 * Real.pi * x) := by
    rw [AddCircle.fourier_coe_apply, circleMap]
    push_cast
    simp only [one_mul, zero_add]
    congr 1; ring
  have m : Measurable fun t : UnitAddCircle => Real.log ‖Q.eval (AddCircle.fourier 1 t)‖ :=
    Real.measurable_log.comp (Q.continuous.comp (AddCircle.fourier 1).continuous).norm.measurable
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  have mp := UnitAddCircle.measurePreserving_mk 0
  constructor
  · rw [← volume_haar, ← mp.integrable_comp m.aestronglyMeasurable]
    have := (Q.intervalIntegrable_mahlerMeasure).comp_mul_left (c := 2 * Real.pi)
    rw [zero_div, div_self hp, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
    rw [zero_add]
    refine Integrable.congr this (.of_forall fun x => ?_)
    simp only [Function.comp_apply, e]
  · rw [← volume_haar, ← UnitAddCircle.intervalIntegral_preimage 0, Polynomial.logMahlerMeasure_def,
      Real.circleAverage_def]
    simp only [e]
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.log ‖Q.eval (circleMap 0 1 x)‖) hp]
    simp

/-- log |1 + p| has nonnegative mean for negative frequencies. -/
lemma log_before {p : C(UnitAddCircle, ℂ)} (hp : p ∈ before) :
    Integrable (fun t => Real.log ‖1 + p t‖) haarAddCircle ∧
    0 ≤ ∫ t, Real.log ‖1 + p t‖ ∂haarAddCircle ∧ ∀ᵐ t ∂haarAddCircle, 1 + p t ≠ 0 := by
  obtain ⟨Q, Q0, hQ⟩ := before_poly hp
  have e (t) : ‖1 + p t‖ = ‖(1 + Q).eval (AddCircle.fourier 1 t)‖ := by
    rw [← RCLike.norm_conj, map_add, map_one, hQ, Polynomial.eval_add, Polynomial.eval_one]
  have c : (1 + Q).coeff 0 = 1 := by simp [Q0]
  have ne : 1 + Q ≠ 0 := fun q => by rw [q] at c; simp at c
  obtain ⟨i, v⟩ := log_poly (1 + Q)
  simp only [e]
  refine ⟨i, ?_, ?_⟩
  · have := (1 + Q).norm_coeff_le_choose_mul_mahlerMeasure 0
    rw [c, norm_one, Nat.choose_zero_right, Nat.cast_one, one_mul] at this
    rw [v, Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    exact Real.log_nonneg this
  · have := (finite_roots ne).measure_zero (haarAddCircle (T := 1))
    refine ae_iff.mpr (measure_mono_null (fun t ht => ?_) this)
    have ht : 1 + p t = 0 := by simpa using ht
    have := e t
    rw [ht, norm_zero] at this
    exact norm_eq_zero.mp this.symm

namespace Symbol
variable (s : Symbol)

/-- Szegő, lower bound. -/
theorem mean_le {p : C(UnitAddCircle, ℂ)} (hp : p ∈ before) : GM s.f ≤ ‖s.emb (1 + p)‖ ^ 2 := by
  by_cases h : (∀ᵐ t ∂haarAddCircle, 0 < s.f t) ∧
      Integrable (fun t => Real.log (s.f t)) haarAddCircle
  swap
  · rw [GM, ite_eq_right h]; positivity
  obtain ⟨i, pos, ne⟩ := log_before hp
  rw [GM, ite_eq_left h, norm_emb]
  set A := ∫ t, Real.log (s.f t) ∂haarAddCircle
  let L (t : UnitAddCircle) : ℝ := Real.log (s.f t) + 2 * Real.log ‖1 + p t‖
  have iL : Integrable L (haarAddCircle (T := 1)) := h.2.add (i.const_mul 2)
  have vL : A ≤ ∫ t, L t ∂haarAddCircle := by
    rw [integral_add h.2 (i.const_mul 2), integral_const_mul]
    linarith
  calc
    Real.exp A ≤ Real.exp A * (1 + (∫ t, L t ∂haarAddCircle) - A) :=
      le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)
    _ = ∫ t, Real.exp A * (1 + L t - A) ∂haarAddCircle := by
      have a := integral_sub (f := fun t => 1 + L t) (g := fun _ => A) (μ := haarAddCircle (T := 1))
        ((integrable_const 1).add iL) (integrable_const A)
      have b := integral_add (f := fun _ => (1:ℝ)) (g := L) (μ := haarAddCircle (T := 1))
        (integrable_const 1) iL
      rw [integral_const_mul, a, b]
      simp
    _ ≤ _ := by
      refine integral_mono_ae ((((integrable_const 1).add iL).sub (integrable_const A)).const_mul _)
        (s.integrable_sq _) ?_
      filter_upwards [h.1, ne] with t a b
      have n0 : 0 < ‖1 + p t‖ := norm_pos_iff.mpr b
      have x : s.f t * ‖(1 + p) t‖ ^ 2 = Real.exp A * Real.exp (L t - A) := by
        rw [← Real.exp_add, add_sub_cancel, Real.exp_add, Real.exp_log a, two_mul, Real.exp_add,
          Real.exp_log n0, sq]
        rfl
      rw [x]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have := Real.add_one_le_exp (L t - A)
      linarith

lemma norm_emb_le (g : C(UnitAddCircle, ℂ)) : ‖s.emb g‖ ≤ ‖g‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_emb]
  calc
    _ ≤ ∫ _t, ‖g‖ ^ 2 ∂(haarAddCircle (T := 1)) := by
      refine integral_mono (s.integrable_sq g) (integrable_const _) fun t => ?_
      have := pow_le_pow_left₀ (norm_nonneg _) (g.norm_coe_le_norm t) 2
      exact (mul_le_of_le_one_left (sq_nonneg _) (s.le_one t)).trans this
    _ = _ := by simp

lemma emb_cont : Continuous s.emb :=
  AddMonoidHomClass.continuous_of_bound s.emb 1 fun g => by
    rw [one_mul]; exact s.norm_emb_le g

end Symbol

lemma cont_int {E : Type*} [NormedAddCommGroup E] {g : UnitAddCircle → E} (h : Continuous g) :
    Integrable g (haarAddCircle (T := 1)) :=
  h.integrable_of_hasCompactSupport (.of_compactSpace g)

lemma before_int {g : C(UnitAddCircle, ℂ)} (hg : g ∈ before) :
    ∫ t, g t ∂(haarAddCircle (T := 1)) = 0 := by
  induction hg using Submodule.span_induction with
  | mem p h =>
    obtain ⟨m, hm, rfl⟩ := h
    have hm : m < 0 := hm
    have := congrFun (AddCircle.fourierCoeff_fourier (T := 1) m) 0
    rw [Pi.single_eq_of_ne hm.ne', AddCircle.fourierCoeff] at this
    simpa using this
  | zero => simp
  | add p q _ _ hp hq =>
    have := integral_add (cont_int p.continuous) (cont_int q.continuous)
    rw [hp, hq, add_zero] at this
    exact this
  | smul c p _ hp =>
    have := integral_const_mul (μ := haarAddCircle (T := 1)) c p
    rw [hp, mul_zero] at this
    exact this

/-- Real continuous functions are uniformly close to a constant plus 2 Re g, g ∈ `before`. -/
lemma approx_real {w : UnitAddCircle → ℝ} (hw : Continuous w) {η : ℝ} (hη : 0 < η) :
    ∃ α : ℝ, ∃ g ∈ before, (∀ t, |w t - (α + 2 * (g t).re)| ≤ η) ∧
      α ≤ (∫ t, w t ∂haarAddCircle) + η := by
  let W : C(UnitAddCircle, ℂ) := ⟨fun t => (w t : ℂ), Complex.continuous_ofReal.comp hw⟩
  have hW : W ∈ (Submodule.span ℂ (Set.range (AddCircle.fourier (T := 1)))).topologicalClosure := by
    rw [AddCircle.span_fourier_closure_eq_top]; trivial
  obtain ⟨P, hP, close⟩ := Metric.mem_closure_iff.mp hW η hη
  have form : ∃ a : ℂ, ∃ g ∈ before, ∃ h ∈ before, ∀ t, P t = a + g t + conj (h t) := by
    clear close
    induction hP using Submodule.span_induction with
    | mem p h =>
      obtain ⟨m, rfl⟩ := h
      rcases lt_trichotomy m 0 with hm | rfl | hm
      · exact ⟨0, _, char_before hm, 0, before.zero_mem, by simp⟩
      · exact ⟨1, 0, before.zero_mem, 0, before.zero_mem, by simp⟩
      · refine ⟨0, 0, before.zero_mem, _, char_before (neg_lt_zero.mpr hm), fun t => ?_⟩
        rw [← AddCircle.fourier_neg, neg_neg]; simp
    | zero => exact ⟨0, 0, before.zero_mem, 0, before.zero_mem, by simp⟩
    | add p q _ _ hp hq =>
      obtain ⟨a, g, hg, h, hh, e⟩ := hp
      obtain ⟨a', g', hg', h', hh', e'⟩ := hq
      refine ⟨a + a', g + g', before.add_mem hg hg', h + h', before.add_mem hh hh', fun t => ?_⟩
      simp only [add_apply, e, e', map_add]; ring
    | smul c p _ hp =>
      obtain ⟨a, g, hg, h, hh, e⟩ := hp
      refine ⟨c * a, c • g, before.smul_mem c hg, conj c • h, before.smul_mem _ hh, fun t => ?_⟩
      simp only [smul_apply, smul_eq_mul, e, map_mul, Complex.conj_conj]; ring
  obtain ⟨a, g, hg, h, hh, e⟩ := form
  have hG : (2⁻¹ : ℂ) • (g + h) ∈ before := before.smul_mem _ (before.add_mem hg hh)
  have key (t) : |w t - (a.re + 2 * (((2⁻¹ : ℂ) • (g + h)) t).re)| ≤ η := by
    have b : ‖W t - P t‖ ≤ η := by
      have := (ContinuousMap.dist_apply_le_dist (f := W) (g := P) t).trans close.le
      rwa [dist_eq_norm] at this
    refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans b)
    congr 1
    rw [Complex.sub_re, e t]
    have : (((2⁻¹ : ℂ) • (g + h)) t).re = 2⁻¹ * ((g t).re + (h t).re) := by
      simp [Complex.mul_re]
    rw [this]
    simp [W]
    ring
  refine ⟨a.re, _, hG, key, ?_⟩
  set G := (2⁻¹ : ℂ) • (g + h)
  have z : ∫ t, (G t).re ∂(haarAddCircle (T := 1)) = 0 := by
    have := integral_re (cont_int G.continuous) (𝕜 := ℂ)
    simp only [RCLike.re_eq_complex_re] at this
    rw [this, before_int hG]; rfl
  have i := cont_int (Complex.continuous_re.comp G.continuous)
  have v : ∫ t, (a.re + 2 * (G t).re) ∂(haarAddCircle (T := 1)) = a.re := by
    have := integral_add (integrable_const a.re) (i.const_mul 2)
    rw [integral_const_mul] at this
    simp only [Function.comp_apply] at this
    rw [this, z]; simp
  calc
    a.re = ∫ t, (a.re + 2 * (G t).re) ∂(haarAddCircle (T := 1)) := v.symm
    _ ≤ ∫ t, (w t + η) ∂haarAddCircle := by
      refine integral_mono ((integrable_const _).add (i.const_mul 2))
        ((cont_int hw).add (integrable_const _)) fun t => ?_
      have := (abs_le.mp (key t)).1
      change a.re + 2 * (G t).re ≤ w t + η
      linarith
    _ = _ := by
      have := integral_add (cont_int hw) (integrable_const (μ := haarAddCircle (T := 1)) η)
      rw [this]; simp

/-- exp(-g) is a uniform limit of 1 + p with p ∈ `before`. -/
lemma approx_exp {g : C(UnitAddCircle, ℂ)} (hg : g ∈ before) :
    ∃ F : C(UnitAddCircle, ℂ), (∀ t, F t = Complex.exp (-g t)) ∧
      ∃ p : ℕ → C(UnitAddCircle, ℂ), (∀ n, p n ∈ before) ∧
        Tendsto (fun n => 1 + p n) atTop (𝓝 F) := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-g)
  refine ⟨_, fun t => ?_, fun n => ∑ k ∈ range n, ((k + 1).factorial⁻¹ : ℂ) • (-g) ^ (k + 1),
    fun n => before.sum_mem fun k _ => before.smul_mem _ (before_pow (before.neg_mem hg) k),
    ((tendsto_add_atTop_iff_nat 1).mpr hs.tendsto_sum_nat).congr fun n => ?_⟩
  · have a := hs.mapL (ContinuousMap.evalCLM ℂ t)
    have b := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-g t)
    rw [Complex.exp_eq_exp_ℂ]
    exact a.unique (b.congr_fun fun n => by simp)
  · rw [sum_range_succ', add_comm]
    simp

lemma exp_lip {x B : ℝ} (hx : x ≤ B) : Real.exp x ≤ 1 + Real.exp B * |x| := by
  rcases le_total x 0 with h | h
  · have := Real.exp_le_one_iff.mpr h
    have := mul_nonneg (Real.exp_pos B).le (abs_nonneg x)
    linarith
  · have a := Real.add_one_le_exp (-x)
    have b : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have c := Real.exp_le_exp.mpr hx
    rw [abs_of_nonneg h]
    nlinarith [mul_le_mul_of_nonneg_left a (Real.exp_pos x).le, mul_le_mul_of_nonneg_right c h]

namespace Symbol
variable (s : Symbol)

/-- Szegő, upper bound for a symbol bounded below. -/
lemma mean_lt_of_bounded {d : ℝ} (h0 : 0 < d) (hd : ∀ t, d ≤ s.f t) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ before, ‖s.emb (1 + p)‖ ^ 2 <
      Real.exp (∫ t, Real.log (s.f t) ∂haarAddCircle) + ε := by
  set I := ∫ t, Real.log (s.f t) ∂haarAddCircle
  let u (t : UnitAddCircle) : ℝ := Real.log (s.f t)
  let B : ℝ := -Real.log d
  have pos (t) : 0 < s.f t := h0.trans_le (hd t)
  have u0 (t) : u t ≤ 0 := Real.log_nonpos (s.nonneg t) (s.le_one t)
  have uB (t) : -B ≤ u t := by simpa [B, u] using Real.log_le_log h0 (hd t)
  have um : Measurable u := Real.measurable_log.comp s.meas
  have ui : Integrable u (haarAddCircle (T := 1)) := by
    refine Integrable.of_bound um.aestronglyMeasurable B (.of_forall fun t => ?_)
    rw [Real.norm_of_nonpos (u0 t)]; linarith [uB t]
  obtain ⟨η, hη, small⟩ : ∃ η : ℝ, 0 < η ∧
      Real.exp (I + 3 * η) * (1 + Real.exp B * η) < Real.exp I + ε := by
    have c : Continuous fun η : ℝ => Real.exp (I + 3 * η) * (1 + Real.exp B * η) := by fun_prop
    have l := c.tendsto 0
    simp only [mul_zero, add_zero, mul_one] at l
    have ev := (l.mono_left nhdsWithin_le_nhds).eventually_lt_const (u := Real.exp I + ε)
      (by linarith) (l := 𝓝[>] (0:ℝ))
    obtain ⟨η, a, b⟩ := (ev.and self_mem_nhdsWithin).exists
    exact ⟨η, b, a⟩
  obtain ⟨w0, close, -⟩ := ui.exists_boundedContinuous_integral_sub_le hη
  let w (t : UnitAddCircle) : ℝ := max (min (w0 t) 0) (-B)
  have wc : Continuous w := (w0.continuous.min continuous_const).max continuous_const
  have wB (t) : -B ≤ w t := le_max_right _ _
  have near (t) : |u t - w t| ≤ ‖u t - w0 t‖ := by
    have e : u t = max (min (u t) 0) (-B) := by rw [min_eq_left (u0 t), max_eq_left (uB t)]
    rw [Real.norm_eq_abs]
    nth_rewrite 1 [e]
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    simp
  have wi : Integrable (fun t => |u t - w t|) (haarAddCircle (T := 1)) := (ui.sub (cont_int wc)).abs
  have dist : ∫ t, |u t - w t| ∂haarAddCircle ≤ η :=
    (integral_mono wi (ui.sub (cont_int w0.continuous)).norm near).trans close
  obtain ⟨α, g, hg, hw, hα⟩ := approx_real wc hη
  have mean : α + η ≤ I + 3 * η := by
    have a : ∫ t, w t ∂haarAddCircle ≤ I + ∫ t, |u t - w t| ∂haarAddCircle := by
      rw [← integral_add ui wi]
      refine integral_mono (cont_int wc) (ui.add wi) fun t => ?_
      have := neg_abs_le (u t - w t)
      change w t ≤ u t + |u t - w t|
      linarith
    linarith
  obtain ⟨F, hF, p, hp, lim⟩ := approx_exp hg
  have size : ‖s.emb F‖ ^ 2 < Real.exp I + ε := by
    refine lt_of_le_of_lt ?_ small
    rw [norm_emb]
    calc
      _ ≤ ∫ t, Real.exp (I + 3 * η) * (1 + Real.exp B * |u t - w t|) ∂haarAddCircle := by
        refine integral_mono (s.integrable_sq F)
          (((integrable_const 1).add (wi.const_mul _)).const_mul _) fun t => ?_
        have e : s.f t * ‖F t‖ ^ 2 = Real.exp (u t - 2 * (g t).re) := by
          rw [hF, Complex.norm_exp, ← Real.exp_natCast_mul, sub_eq_add_neg, Real.exp_add,
            Real.exp_log (pos t)]
          congr 2
          simp
        have l : u t - 2 * (g t).re ≤ (I + 3 * η) + (u t - w t) := by
          have := (abs_le.mp (hw t)).2
          linarith
        change s.f t * ‖F t‖ ^ 2 ≤ _
        rw [e]
        refine (Real.exp_le_exp.mpr l).trans ?_
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_left (exp_lip (by linarith [u0 t, wB t])) (Real.exp_pos _).le
      _ = Real.exp (I + 3 * η) * (1 + Real.exp B * ∫ t, |u t - w t| ∂haarAddCircle) := by
        have := integral_add (integrable_const (μ := haarAddCircle (T := 1)) (1:ℝ))
          (wi.const_mul (Real.exp B))
        rw [integral_const_mul, this, integral_const_mul]
        simp
      _ ≤ _ := by gcongr
  have ev := ((((s.emb_cont.tendsto F).comp lim).norm).pow 2).eventually_lt_const size
  obtain ⟨n, hn⟩ := ev.exists
  exact ⟨p n, hp n, hn⟩

/-- Szegő, upper bound. -/
theorem mean_lt {ε : ℝ} (hε : 0 < ε) : ∃ p ∈ before, ‖s.emb (1 + p)‖ ^ 2 < GM s.f + ε := by
  obtain ⟨n, hn⟩ := (s.tendsto_GM.eventually_lt_const
    (show GM s.f < GM s.f + ε / 2 by linarith)).exists
  let r : Symbol :=
    { f := fun t => max (s.f t) (step n)
      meas := s.meas.max measurable_const
      nonneg := fun t => (s.nonneg t).trans (le_max_left _ _)
      le_one := fun t => max_le (s.le_one t) (step_le n) }
  obtain ⟨p, hp, lt⟩ := r.mean_lt_of_bounded (step_pos n) (fun t => le_max_right _ _) (half_pos hε)
  refine ⟨p, hp, ?_⟩
  have le : ‖s.emb (1 + p)‖ ^ 2 ≤ ‖r.emb (1 + p)‖ ^ 2 := by
    rw [norm_emb, norm_emb]
    exact integral_mono (s.integrable_sq _) (r.integrable_sq _) fun t =>
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have e : ∫ t, Real.log (r.f t) ∂haarAddCircle = ∫ t, s.cut (step n) t ∂haarAddCircle := rfl
  rw [e] at lt
  linarith

end Symbol
end Past
