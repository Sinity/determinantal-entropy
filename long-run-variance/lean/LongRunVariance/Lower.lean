import LongRunVariance.Statement
import Mathlib.NumberTheory.ZetaValues

/-!
# The lower bound `V · S ≥ 1/384`

Two independent weighted sums with the same law are compared modulo one.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace LongRunVariance

/-! ### The squared distance to the half-integers -/

/-- Fourier expansion on `[0,1]`. -/
lemma hasSum_dist_sq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun r : ℕ => 1 / (r : ℝ) ^ 2 * Real.cos (2 * Real.pi * r * x))
      (Real.pi ^ 2 * ((x - 1 / 2) ^ 2 - 1 / 12)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have e : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval x
      = x ^ 2 - x + 1 / 6 := by
    simp only [Polynomial.bernoulli, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [bernoulli, bernoulli', Nat.choose, Finset.sum_range_succ, bernoulli'_one,
      bernoulli'_two, bernoulli'_zero, Polynomial.eval_monomial]
    ring
  rw [e] at h
  convert h using 1
  norm_num [Nat.factorial]
  ring

/-- The square of `t + w` for a half-integer `w` dominates the Fourier series. -/
lemma sq_add_halfInt_ge (t : ℝ) (k : ℤ) :
    Real.pi ^ 2 * ((t + (k + 1 / 2)) ^ 2 - 1 / 12) ≥
      ∑' r : ℕ, 1 / (r : ℝ) ^ 2 * Real.cos (2 * Real.pi * r * t) := by
  have hx : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h := (hasSum_dist_sq hx).tsum_eq
  have hc : ∀ r : ℕ, Real.cos (2 * Real.pi * r * t) =
      Real.cos (2 * Real.pi * r * Int.fract t) := by
    intro r
    have : 2 * Real.pi * r * t =
        2 * Real.pi * r * Int.fract t + ((r * ⌊t⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      have := Int.floor_add_fract t
      nth_rewrite 1 [← this]
      ring
    rw [this, Real.cos_add_int_mul_two_pi]
  simp_rw [hc]
  rw [h]
  have hp : 0 < Real.pi ^ 2 := by positivity
  apply mul_le_mul_of_nonneg_left _ hp.le
  have e : t + (k + 1 / 2) = Int.fract t + ((⌊t⌋ + k : ℤ) : ℝ) + 1 / 2 := by
    push_cast
    have := Int.floor_add_fract t
    linarith
  rw [e]
  generalize ⌊t⌋ + k = j
  obtain ⟨h0, h1⟩ := hx
  generalize Int.fract t = x at *
  rcases (by lia : 0 ≤ j ∨ j = -1 ∨ j ≤ -2) with hj | hj | hj
  · have : (0 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  · subst hj
    push_cast
    nlinarith
  · have : (j : ℝ) ≤ -2 := by exact_mod_cast hj
    nlinarith

/-- For independent copies, `E ‖(A - B) + half-integer‖² ≥ 1/12`. -/
lemma integral_sq_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B U : Ω → ℝ} (hA : Measurable A) (hB : Measurable B) (hAB : IndepFun A B μ)
    (hid : μ.map B = μ.map A) (hU : Integrable (fun ω => U ω ^ 2) μ)
    (h : ∀ᵐ ω ∂μ, ∃ k : ℤ, U ω = A ω - B ω + (k + 1 / 2)) :
    1 / 12 ≤ ∫ ω, U ω ^ 2 ∂μ := by
  set F : ℕ → Ω → ℝ := fun r ω => 1 / (r : ℝ) ^ 2 * Real.cos (2 * Real.pi * r * (A ω - B ω))
  have hFm : ∀ r, Measurable (F r) := fun r => by fun_prop
  have hFb : ∀ r ω, ‖F r ω‖ ≤ 1 / (r : ℝ) ^ 2 := by
    intro r ω
    simp only [F, norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ) ^ 2)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hFi : ∀ r, Integrable (F r) μ := fun r =>
    Integrable.of_bound (hFm r).aestronglyMeasurable _ (Eventually.of_forall (hFb r))
  have hs : Summable (fun r : ℕ => 1 / (r : ℝ) ^ 2) := Real.summable_one_div_nat_pow.2 one_lt_two
  have hs' : Summable (fun r => ∫ ω, ‖F r ω‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun r => integral_nonneg fun ω => norm_nonneg _) (fun r => ?_) hs
    calc ∫ ω, ‖F r ω‖ ∂μ ≤ ∫ _, 1 / (r : ℝ) ^ 2 ∂μ :=
          integral_mono (hFi r).norm (integrable_const _) (hFb r)
      _ = 1 / (r : ℝ) ^ 2 := by simp
  have hint := hasSum_integral_of_summable_integral_norm hFi hs'
  have hpos : ∀ r, 0 ≤ ∫ ω, F r ω ∂μ := by
    intro r
    set c : ℝ → ℝ := fun x => Real.cos (2 * Real.pi * r * x)
    set s : ℝ → ℝ := fun x => Real.sin (2 * Real.pi * r * x)
    have hc : Measurable c := by fun_prop
    have hsm : Measurable s := by fun_prop
    have bc : ∀ {Y : Ω → ℝ}, Measurable Y → Integrable (fun ω => c (Y ω)) μ := fun hY =>
      Integrable.of_bound (hc.comp hY).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => Real.abs_cos_le_one _)
    have bs : ∀ {Y : Ω → ℝ}, Measurable Y → Integrable (fun ω => s (Y ω)) μ := fun hY =>
      Integrable.of_bound (hsm.comp hY).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => Real.abs_sin_le_one _)
    have e1 : ∀ ω, F r ω = 1 / (r : ℝ) ^ 2 * (c (A ω) * c (B ω) + s (A ω) * s (B ω)) := by
      intro ω
      simp only [F, c, s, mul_sub, Real.cos_sub]
    have ic : ∫ ω, c (A ω) * c (B ω) ∂μ = (∫ ω, c (A ω) ∂μ) * ∫ ω, c (B ω) ∂μ :=
      (hAB.comp hc hc).integral_fun_mul_eq_mul_integral (bc hA).aestronglyMeasurable
        (bc hB).aestronglyMeasurable
    have is : ∫ ω, s (A ω) * s (B ω) ∂μ = (∫ ω, s (A ω) ∂μ) * ∫ ω, s (B ω) ∂μ :=
      (hAB.comp hsm hsm).integral_fun_mul_eq_mul_integral (bs hA).aestronglyMeasurable
        (bs hB).aestronglyMeasurable
    have tr : ∀ g : ℝ → ℝ, Measurable g → ∫ ω, g (B ω) ∂μ = ∫ ω, g (A ω) ∂μ := by
      intro g hg
      rw [← integral_map hB.aemeasurable hg.aestronglyMeasurable,
        ← integral_map hA.aemeasurable hg.aestronglyMeasurable, hid]
    simp_rw [e1]
    rw [integral_const_mul, integral_add, ic, is, tr c hc, tr s hsm]
    · have := mul_self_nonneg (∫ ω, c (A ω) ∂μ)
      have := mul_self_nonneg (∫ ω, s (A ω) ∂μ)
      positivity
    · exact (hAB.comp hc hc).integrable_mul (bc hA) (bc hB)
    · exact (hAB.comp hsm hsm).integrable_mul (bs hA) (bs hB)
  have h0 : 0 ≤ ∫ ω, ∑' r, F r ω ∂μ := hint.tsum_eq ▸ tsum_nonneg hpos
  have hle : ∫ ω, ∑' r, F r ω ∂μ ≤ ∫ ω, Real.pi ^ 2 * (U ω ^ 2 - 1 / 12) ∂μ := by
    apply integral_mono_ae
    · refine Integrable.of_bound (C := ∑' r : ℕ, 1 / (r : ℝ) ^ 2) ?_ ?_
      · exact (Measurable.tsum hFm).aestronglyMeasurable
      · refine Eventually.of_forall fun ω => ?_
        exact tsum_of_norm_bounded hs.hasSum fun r => hFb r ω
    · exact (hU.sub (integrable_const _)).const_mul _
    · filter_upwards [h] with ω ⟨k, hk⟩
      rw [hk]
      exact sq_add_halfInt_ge _ k
  rw [integral_const_mul, integral_sub hU (integrable_const _)] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  have := h0.trans hle
  have hp : 0 < Real.pi ^ 2 := by positivity
  have := nonneg_of_mul_nonneg_right this hp
  linarith

end LongRunVariance
