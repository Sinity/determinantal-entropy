import LongRunVariance.Lower
import LongRunVariance.Moments

/-!
# Proposition `lower`: `V · S ≥ 1/384`
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace LongRunVariance

/-- Triangular coefficients with peak at `p + 1`. -/
noncomputable def tri (p : ℕ) (k : ℕ) : ℝ :=
  if k < p + 1 then k / (p + 1) else 2 - k / (p + 1)

lemma tri_left {p k : ℕ} (hk : k ≤ p + 1) : tri p k = k / (p + 1) := by
  unfold tri
  split_ifs with h
  · rfl
  · have : k = p + 1 := by lia
    subst this
    push_cast
    have : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

lemma tri_right (p k : ℕ) : tri p (p + 1 + k) = 1 - k / (p + 1) := by
  unfold tri
  rw [ite_eq_right (by lia)]
  push_cast
  have : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma sum_id (n : ℕ) : ∑ k ∈ range n, (k : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_sq (n : ℕ) : ∑ k ∈ range n, (k : ℝ) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_tri_sq (p : ℕ) :
    ∑ k ∈ range (p + 1 + (p + 1)), tri p k ^ 2 = (2 * (p + 1 : ℝ) ^ 2 + 1) / (3 * (p + 1)) := by
  have h0 : (p : ℝ) + 1 ≠ 0 := by positivity
  rw [sum_range_add]
  have e1 : ∑ k ∈ range (p + 1), tri p k ^ 2 =
      ∑ k ∈ range (p + 1), (k : ℝ) ^ 2 / (p + 1) ^ 2 :=
    sum_congr rfl fun k hk => by rw [tri_left (mem_range.1 hk).le, div_pow]
  have e2 : ∑ k ∈ range (p + 1), tri p (p + 1 + k) ^ 2 =
      ∑ k ∈ range (p + 1), (1 - 2 / (p + 1) * k + (k : ℝ) ^ 2 / (p + 1) ^ 2) :=
    sum_congr rfl fun k _ => by rw [tri_right]; field_simp; ring
  rw [e1, e2, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, sum_id, sum_sq]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  field_simp
  ring

lemma sum_tri_mul (p : ℕ) :
    ∑ k ∈ range (p + 1 + p), tri p k * tri p (k + 1) =
      (2 * (p + 1 : ℝ) ^ 2 + 1) / (3 * (p + 1)) - 1 / (p + 1) := by
  have h0 : (p : ℝ) + 1 ≠ 0 := by positivity
  rw [sum_range_add]
  have e1 : ∑ k ∈ range (p + 1), tri p k * tri p (k + 1) =
      ∑ k ∈ range (p + 1), ((k : ℝ) ^ 2 + k) / (p + 1) ^ 2 :=
    sum_congr rfl fun k hk => by
      have := mem_range.1 hk
      rw [tri_left this.le, tri_left (by lia)]
      push_cast
      field_simp
  have e2 : ∑ k ∈ range p, tri p (p + 1 + k) * tri p (p + 1 + k + 1) =
      ∑ k ∈ range p, ((p + 1 : ℝ) ^ 2 - (p + 1) + (-(2 * (p + 1)) + 1) * k + (k : ℝ) ^ 2) /
        (p + 1) ^ 2 :=
    sum_congr rfl fun k _ => by
      rw [add_assoc (p + 1) k 1, tri_right, tri_right]
      push_cast
      field_simp
      ring
  rw [e1, e2, ← sum_div, ← sum_div, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
    sum_id, sum_sq, sum_id, sum_sq]
  simp only [sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℤ → Ω → ℝ}

namespace Admissible

omit [IsProbabilityMeasure μ] in
lemma sum_halfInt (h : Admissible μ X) (a : ℤ) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∃ j : ℤ, ∑ k ∈ range n, X (a + k) ω = j + (n : ℝ) / 2 := by
  have : ∀ᵐ ω ∂μ, ∀ i, ∃ k : ℤ, X i ω = k + 1 / 2 := ae_all_iff.2 h.halfInteger
  filter_upwards [this] with ω hω
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨k, hk⟩ := hω (a + n)
    refine ⟨j + k, ?_⟩
    rw [sum_range_succ, hj, hk]
    push_cast
    ring

/-- The inequality obtained from the triangular sum with peak at the odd site `2q + 1`. -/
lemma triangle_bound (h : Admissible μ X) (q : ℕ) :
    1 / 12 ≤ (∫ ω, X 0 ω * X 0 ω ∂μ) * ((2 * (2 * q + 1 : ℝ) ^ 2 + 1) / (3 * (2 * q + 1))) +
      2 * (∫ ω, X 0 ω * X 1 ω ∂μ) *
        ((2 * (2 * q + 1 : ℝ) ^ 2 + 1) / (3 * (2 * q + 1)) - 1 / (2 * q + 1)) := by
  set p := 2 * q with hp
  set φ : (ℤ → ℝ) → ℝ := fun x => ∑ k ∈ range (p + 1), (k : ℝ) / (p + 1) * x k
  have hφ : Measurable φ := by fun_prop
  set A : Ω → ℝ := fun ω => φ fun i => X i ω
  set B : Ω → ℝ := fun ω => φ fun i => X (i + (p + 1 : ℕ)) ω
  have hA : Measurable A := by
    have := h.measurable_path 0
    simp only [add_zero] at this
    exact hφ.comp this
  have hB : Measurable B := hφ.comp (h.measurable_path _)
  have hid : μ.map B = μ.map A := h.map_shift hφ _
  have hind : IndepFun A B μ := by
    have hi := h.oneDependent (Set.Icc 1 p) (Set.Icc (p + 2) (2 * p + 1)) (by
      intro i hi j hj
      simp only [Set.mem_Icc] at hi hj
      rw [abs_sub_comm, lt_abs]
      left
      lia)
    set f : (Set.Icc (1 : ℤ) p → ℝ) → ℝ := fun y => ∑ k ∈ range (p + 1),
      if hk : (k : ℤ) ∈ Set.Icc (1 : ℤ) p then (k : ℝ) / (p + 1) * y ⟨k, hk⟩ else 0
    set g : (Set.Icc ((p : ℤ) + 2) (2 * p + 1) → ℝ) → ℝ := fun y => ∑ k ∈ range (p + 1),
      if hk : ((k + (p + 1 : ℕ) : ℤ)) ∈ Set.Icc ((p : ℤ) + 2) (2 * p + 1) then
        (k : ℝ) / (p + 1) * y ⟨_, hk⟩ else 0
    have hf : Measurable f := by
      apply Finset.measurable_fun_sum
      intro k _
      split_ifs
      · fun_prop
      · fun_prop
    have hg : Measurable g := by
      apply Finset.measurable_fun_sum
      intro k _
      split_ifs
      · fun_prop
      · fun_prop
    convert hi.comp hf hg using 1
    · ext ω
      simp only [A, φ, f, Function.comp]
      apply sum_congr rfl
      intro k hk
      have hk := mem_range.1 hk
      split_ifs with hk'
      · rfl
      · have : k = 0 := by
          simp only [Set.mem_Icc] at hk'
          lia
        simp [this]
    · ext ω
      simp only [B, φ, g, Function.comp]
      apply sum_congr rfl
      intro k hk
      have hk := mem_range.1 hk
      split_ifs with hk'
      · rfl
      · have : k = 0 := by
          simp only [Set.mem_Icc] at hk'
          lia
        simp [this]
  set U : Ω → ℝ := fun ω => ∑ k ∈ range (p + 1 + p + 1), tri p k * X (0 + k) ω
  have hU : Integrable (fun ω => U ω ^ 2) μ := (h.integrable_sum (tri p) _ 0).integrable_sq
  have key := integral_sq_ge hA hB hind hid hU (by
    filter_upwards [h.sum_halfInt (p + 1 : ℕ) (p + 1)] with ω ⟨j, hj⟩
    refine ⟨j + q, ?_⟩
    have e : U ω = A ω - B ω + ∑ k ∈ range (p + 1), X ((p + 1 : ℕ) + k) ω := by
      simp only [U, A, B, φ]
      rw [show p + 1 + p + 1 = p + 1 + (p + 1) by ring, sum_range_add, add_comm_sub,
        ← sum_sub_distrib]
      congr 1
      · apply sum_congr rfl
        intro k hk
        rw [tri_left (mem_range.1 hk).le, zero_add]
      · apply sum_congr rfl
        intro k _
        rw [tri_right, zero_add, add_comm (k : ℤ)]
        push_cast
        ring
    rw [e, hj]
    push_cast [hp]
    ring)
  have e := h.integral_sum_sq (tri p) (p + 1 + p) 0
  rw [show p + 1 + p + 1 = p + 1 + (p + 1) by ring, sum_tri_sq, sum_tri_mul] at e
  simp only [U] at key
  rw [show p + 1 + p + 1 = p + 1 + (p + 1) by ring, e] at key
  push_cast [hp] at key
  exact key

end Admissible

/-- **Proposition `lower`.** Every centred stationary one-dependent sequence in `ℤ + 1/2` with
finite second moment satisfies `V · S ≥ 1/384`. -/
theorem lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℤ → Ω → ℝ) (h : Admissible μ X) (v : ℝ) (hv : HasRate μ X v) :
    1 / 384 ≤ v * Var[X 0; μ] := by
  rw [h.variance_zero]
  have hS := h.quarter_le
  have hr := h.rate_eq hv
  set S := ∫ ω, X 0 ω * X 0 ω ∂μ
  set C := ∫ ω, X 0 ω * X 1 ω ∂μ
  set q := ⌊12 * S⌋₊
  have h1 : (q : ℝ) ≤ 12 * S := Nat.floor_le (by linarith)
  have h2 : 12 * S < q + 1 := Nat.lt_floor_add_one _
  have hb := h.triangle_bound q
  change 1 / 12 ≤ S * _ + 2 * C * _ at hb
  have hq : (1 : ℝ) ≤ q := by
    have : 1 ≤ q := Nat.one_le_floor_iff _ |>.2 (by linarith)
    exact_mod_cast this
  set M : ℝ := 2 * q + 1 with hM
  have hMpos : 0 < M := by positivity
  have hb' : 1 / 12 ≤ S / M + 2 * (M ^ 2 - 1) / (3 * M) * v := by
    rw [hr]
    convert hb using 1
    field_simp
    ring
  have hb2 : M - 12 * S ≤ 8 * (M ^ 2 - 1) * v := by
    have := mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 12 * M)
    have e : 12 * M * (S / M + 2 * (M ^ 2 - 1) / (3 * M) * v) =
        12 * S + 8 * (M ^ 2 - 1) * v := by
      field_simp
      ring
    rw [e] at this
    linarith
  have hsq : M ^ 2 - 1 ≤ 48 * S * (M - 12 * S) := by
    nlinarith
  have hMS : 0 < M - 12 * S := by linarith
  have hv0 : 0 < v := by
    by_contra hv
    push Not at hv
    have : 0 ≤ M ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg this (neg_nonneg.2 hv)]
  have hS0 : 0 < S := by linarith
  have : (M - 12 * S) * 1 ≤ (M - 12 * S) * (8 * (48 * S) * v) := by
    calc (M - 12 * S) * 1 ≤ 8 * (M ^ 2 - 1) * v := by linarith
      _ ≤ 8 * (48 * S * (M - 12 * S)) * v := by gcongr
      _ = _ := by ring
  have := le_of_mul_le_mul_left this hMS
  linarith

theorem lowerStatement : LowerStatement := fun μ _ X h v hv => lower μ X h v hv

/-- A bound on the values bounds the variance. -/
lemma Admissible.variance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} (h : Admissible μ X) {B : ℝ}
    (hB : ∀ᵐ ω ∂μ, |X 0 ω| ≤ B) : Var[X 0; μ] ≤ B ^ 2 := by
  rw [h.variance_zero]
  have : ∫ ω, X 0 ω * X 0 ω ∂μ ≤ ∫ _, B ^ 2 ∂μ := by
    apply integral_mono_ae (h.integrable_mul 0 0) (integrable_const _)
    filter_upwards [hB] with ω hω
    rw [← sq]
    exact sq_le_sq' (abs_le.1 hω).1 (abs_le.1 hω).2
  simpa using this

/-- The lower bound of Theorem `main` for every bounded sequence. -/
theorem lower_of_bounded {B : ℝ} (hB : 0 < B) {v : ℝ} (hv : v ∈ rates B) :
    1 / (384 * B ^ 2) ≤ v := by
  obtain ⟨μ, hμ, h, hb, hr⟩ := hv
  have h1 := lower μ _ h v hr
  have h2 := h.variance_le hb
  have h3 : 0 ≤ Var[fun x : ℤ → ℝ => x 0; μ] := variance_nonneg _ _
  have hv0 : 0 ≤ v := by
    by_contra hv
    push Not at hv
    nlinarith [mul_nonneg h3 (neg_nonneg.2 hv.le)]
  have h4 : 1 / 384 ≤ v * B ^ 2 := h1.trans (mul_le_mul_of_nonneg_left h2 hv0)
  rw [div_le_iff₀ (by positivity)]
  linarith

end LongRunVariance
