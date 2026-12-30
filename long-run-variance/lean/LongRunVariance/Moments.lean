import LongRunVariance.Statement

/-!
# Second moments of weighted sums of a one-dependent sequence
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace LongRunVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℤ → Ω → ℝ}

namespace Admissible

omit [IsProbabilityMeasure μ] in
lemma integrable_mul (h : Admissible μ X) (i j : ℤ) : Integrable (fun ω => X i ω * X j ω) μ :=
  (h.memLp i).integrable_mul (h.memLp j)

lemma integrable (h : Admissible μ X) (i : ℤ) : Integrable (X i) μ :=
  (h.memLp i).integrable one_le_two

lemma measurable_path (h : Admissible μ X) (k : ℤ) : Measurable (fun ω i => X (i + k) ω) :=
  Measurable.of_eval fun i => h.measurable (i + k)

/-- Expectations of measurable functions of the path do not change under shifts. -/
lemma integral_shift (h : Admissible μ X) {φ : (ℤ → ℝ) → ℝ} (hφ : Measurable φ) (k : ℤ) :
    ∫ ω, φ (fun i => X (i + k) ω) ∂μ = ∫ ω, φ (fun i => X i ω) ∂μ := by
  have h0 := h.measurable_path 0
  simp only [add_zero] at h0
  rw [← integral_map (h.measurable_path k).aemeasurable hφ.aestronglyMeasurable, h.stationary k,
    integral_map h0.aemeasurable hφ.aestronglyMeasurable]

lemma map_shift (h : Admissible μ X) {φ : (ℤ → ℝ) → ℝ} (hφ : Measurable φ) (k : ℤ) :
    μ.map (fun ω => φ (fun i => X (i + k) ω)) = μ.map (fun ω => φ (fun i => X i ω)) := by
  have h0 := h.measurable_path 0
  simp only [add_zero] at h0
  have := congrArg (Measure.map φ) (h.stationary k)
  rwa [Measure.map_map hφ (h.measurable_path k), Measure.map_map hφ h0] at this

/-- The second moment of one coordinate. -/
lemma moment_self (h : Admissible μ X) (i : ℤ) :
    ∫ ω, X i ω * X i ω ∂μ = ∫ ω, X 0 ω * X 0 ω ∂μ := by
  have := h.integral_shift (φ := fun x => x 0 * x 0) (by fun_prop) i
  simpa using this

/-- The product expectation of two neighbours. -/
lemma moment_succ (h : Admissible μ X) (i : ℤ) :
    ∫ ω, X i ω * X (i + 1) ω ∂μ = ∫ ω, X 0 ω * X 1 ω ∂μ := by
  have := h.integral_shift (φ := fun x => x 0 * x 1) (by fun_prop) i
  simpa [add_comm] using this

lemma moment_far (h : Admissible μ X) {i j : ℤ} (hij : 1 < |i - j|) :
    ∫ ω, X i ω * X j ω ∂μ = 0 := by
  have hi := h.oneDependent {i} {j} (by simpa using hij)
  have hi' : IndepFun (X i) (X j) μ :=
    hi.comp (φ := fun y : ({i} : Set ℤ) → ℝ => y ⟨i, rfl⟩)
      (ψ := fun y : ({j} : Set ℤ) → ℝ => y ⟨j, rfl⟩)
      (measurable_pi_apply (⟨i, rfl⟩ : ({i} : Set ℤ)))
      (measurable_pi_apply (⟨j, rfl⟩ : ({j} : Set ℤ)))
  rw [hi'.integral_fun_mul_eq_mul_integral (h.integrable i).aestronglyMeasurable
    (h.integrable j).aestronglyMeasurable, h.centred, zero_mul]

lemma integrable_sum (h : Admissible μ X) (c : ℕ → ℝ) (n : ℕ) (a : ℤ) :
    MemLp (fun ω => ∑ k ∈ range n, c k * X (a + k) ω) 2 μ :=
  memLp_finsetSum _ fun k _ => (h.memLp (a + k)).const_mul (c k)

/-- Product expectation of a weighted sum with the next coordinate. -/
lemma integral_sum_mul_next (h : Admissible μ X) (c : ℕ → ℝ) (n : ℕ) (a : ℤ) :
    ∫ ω, (∑ k ∈ range (n + 1), c k * X (a + k) ω) * X (a + (n + 1 : ℕ)) ω ∂μ =
      c n * ∫ ω, X 0 ω * X 1 ω ∂μ := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun k _ => (h.integrable_mul _ _).const_mul _, sum_range_succ,
    sum_eq_zero, zero_add, integral_const_mul]
  · have := h.moment_succ (a + n)
    push_cast
    rw [← add_assoc, this]
  · intro k hk
    rw [integral_const_mul, h.moment_far, mul_zero]
    have : k < n := mem_range.1 hk
    rw [abs_sub_comm, lt_abs]
    left
    push_cast
    lia

/-- Second moment of a weighted sum over an interval of sites. -/
lemma integral_sum_sq (h : Admissible μ X) (c : ℕ → ℝ) (n : ℕ) (a : ℤ) :
    ∫ ω, (∑ k ∈ range (n + 1), c k * X (a + k) ω) ^ 2 ∂μ =
      (∫ ω, X 0 ω * X 0 ω ∂μ) * ∑ k ∈ range (n + 1), c k ^ 2 +
        2 * (∫ ω, X 0 ω * X 1 ω ∂μ) * ∑ k ∈ range n, c k * c (k + 1) := by
  induction n with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, range_zero, sum_empty, mul_zero, add_zero]
    have := h.moment_self (a + (0 : ℕ))
    simp_rw [mul_pow, pow_two (X _ _)]
    rw [integral_const_mul, this, mul_comm]
  | succ n ih =>
    have e : ∀ ω, (∑ k ∈ range (n + 1 + 1), c k * X (a + k) ω) ^ 2 =
        (∑ k ∈ range (n + 1), c k * X (a + k) ω) ^ 2 +
        ((2 * c (n + 1)) * ((∑ k ∈ range (n + 1), c k * X (a + k) ω) * X (a + (n + 1 : ℕ)) ω) +
          c (n + 1) ^ 2 * (X (a + (n + 1 : ℕ)) ω * X (a + (n + 1 : ℕ)) ω)) := by
      intro ω
      rw [sum_range_succ _ (n + 1)]
      ring
    simp_rw [e]
    have i1 : Integrable (fun ω => (∑ k ∈ range (n + 1), c k * X (a + k) ω) ^ 2) μ :=
      (h.integrable_sum c (n + 1) a).integrable_sq
    have i2 : Integrable (fun ω => (∑ k ∈ range (n + 1), c k * X (a + k) ω) *
        X (a + (n + 1 : ℕ)) ω) μ :=
      (h.integrable_sum c (n + 1) a).integrable_mul (h.memLp _)
    have i3 : Integrable (fun ω => (2 * c (n + 1)) * ((∑ k ∈ range (n + 1), c k * X (a + k) ω) *
        X (a + (n + 1 : ℕ)) ω) + c (n + 1) ^ 2 * (X (a + (n + 1 : ℕ)) ω * X (a + (n + 1 : ℕ)) ω))
        μ := (i2.const_mul _).add ((h.integrable_mul _ _).const_mul _)
    rw [integral_add i1 i3, integral_add (i2.const_mul _) ((h.integrable_mul _ _).const_mul _), integral_const_mul,
      integral_const_mul, ih, h.integral_sum_mul_next, h.moment_self (a + (n + 1 : ℕ)),
      sum_range_succ _ (n + 1), sum_range_succ (fun k => c k * c (k + 1)) n]
    ring

lemma integral_sum_eq_zero (h : Admissible μ X) (c : ℕ → ℝ) (n : ℕ) (a : ℤ) :
    ∫ ω, ∑ k ∈ range n, c k * X (a + k) ω ∂μ = 0 := by
  rw [integral_finsetSum _ fun k _ => (h.integrable _).const_mul _]
  simp [integral_const_mul, h.centred]

lemma variance_zero (h : Admissible μ X) : Var[X 0; μ] = ∫ ω, X 0 ω * X 0 ω ∂μ := by
  rw [variance_eq_integral (h.measurable 0).aemeasurable, h.centred]
  simp [pow_two]

/-- The sum over the first `n + 1` sites. -/
lemma variance_block (h : Admissible μ X) (n : ℕ) :
    Var[fun ω => ∑ j ∈ Finset.Icc (1 : ℤ) (n + 1 : ℕ), X j ω; μ] =
      (n + 1) * (∫ ω, X 0 ω * X 0 ω ∂μ) + 2 * n * ∫ ω, X 0 ω * X 1 ω ∂μ := by
  have e : (fun ω => ∑ j ∈ Finset.Icc (1 : ℤ) (n + 1 : ℕ), X j ω) =
      fun ω => ∑ k ∈ range (n + 1), (fun _ => (1 : ℝ)) k * X (1 + k) ω := by
    ext ω
    simp only [one_mul]
    symm
    apply Finset.sum_nbij (fun k : ℕ => (1 : ℤ) + k)
    · intro k hk
      simp only [mem_range, Finset.mem_Icc] at *
      lia
    · intro a _ b _ hab
      simpa using hab
    · intro j hj
      simp only [Finset.coe_Icc, Set.mem_Icc, Set.mem_image, coe_range, Set.mem_Iio] at *
      exact ⟨(j - 1).toNat, by lia, by lia⟩
    · intros; rfl
  rw [e, variance_eq_integral (h.integrable_sum _ _ _).aestronglyMeasurable.aemeasurable,
    h.integral_sum_eq_zero]
  simp only [sub_zero]
  rw [h.integral_sum_sq]
  simp
  ring

/-- The limit defining the long-run variance exists and is `S + 2 E X₀X₁`. -/
lemma hasRate (h : Admissible μ X) :
    HasRate μ X ((∫ ω, X 0 ω * X 0 ω ∂μ) + 2 * ∫ ω, X 0 ω * X 1 ω ∂μ) := by
  unfold HasRate
  rw [← tendsto_add_atTop_iff_nat 1]
  set S := ∫ ω, X 0 ω * X 0 ω ∂μ
  set C := ∫ ω, X 0 ω * X 1 ω ∂μ
  have e : ∀ n : ℕ, Var[fun ω => ∑ j ∈ Finset.Icc (1 : ℤ) (n + 1 : ℕ), X j ω; μ] / (n + 1 : ℕ) =
      S + 2 * C - 2 * C * (1 / ((n : ℝ) + 1)) := by
    intro n
    rw [h.variance_block]
    change ((n + 1) * S + 2 * n * C) / _ = _
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  simp_rw [e]
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * C)
    |>.const_sub (S + 2 * C)

lemma rate_eq (h : Admissible μ X) {v : ℝ} (hv : HasRate μ X v) :
    v = (∫ ω, X 0 ω * X 0 ω ∂μ) + 2 * ∫ ω, X 0 ω * X 1 ω ∂μ :=
  tendsto_nhds_unique hv h.hasRate

/-- Half-integers have square at least `1/4`. -/
lemma quarter_le (h : Admissible μ X) : 1 / 4 ≤ ∫ ω, X 0 ω * X 0 ω ∂μ := by
  have : ∫ _, (1 / 4 : ℝ) ∂μ ≤ ∫ ω, X 0 ω * X 0 ω ∂μ := by
    apply integral_mono_ae (integrable_const _) (h.integrable_mul 0 0)
    filter_upwards [h.halfInteger 0] with ω ⟨k, hk⟩
    rw [hk]
    rcases le_or_gt 0 k with hj | hj
    · have : (0 : ℝ) ≤ k := by exact_mod_cast hj
      nlinarith
    · have : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast hj
      nlinarith
  simpa using this

end Admissible

end LongRunVariance
