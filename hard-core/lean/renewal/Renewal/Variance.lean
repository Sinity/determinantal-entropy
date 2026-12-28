import Renewal.Returns

/-! # Nonnegative variance of the number of points in an interval -/

open MeasureTheory ProbabilityTheory

namespace Renewal

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → Bool} {μ : Measure Ω}

namespace HardCore

/-- Covariance of the indicators at `i` and `j`. -/
noncomputable def cov (X : ℤ → Ω → Bool) (μ : Measure Ω) (i j : ℤ) : ℝ :=
  mom X μ ({i} ∪ {j}) - runProb X μ 0 ^ 2

lemma cov_comm (i j : ℤ) : cov X μ i j = cov X μ j i := by rw [cov, cov, Finset.union_comm]

lemma cov_self (h : HardCore X μ) (i : ℤ) : cov X μ i i = runProb X μ 0 - runProb X μ 0 ^ 2 := by
  rw [cov, Finset.union_self, ← run_zero, h.mom_run]

lemma cov_one (h : HardCore X μ) (i : ℤ) : cov X μ i (i + 1) = -runProb X μ 0 ^ 2 := by
  rw [cov, h.mom_adjacent (i := i) (by simp) (by simp)]; ring

lemma cov_two (h : HardCore X μ) (i : ℤ) :
    cov X μ i (i + 2) = runProb X μ 1 - runProb X μ 0 ^ 2 := by
  have : ({i} ∪ {i + 2} : Finset ℤ) = run i 1 := by ext x; simp; omega
  rw [cov, this, h.mom_run]

lemma cov_far (h : HardCore X μ) {i j : ℤ} (d : i + 3 ≤ j) : cov X μ i j = 0 := by
  rw [cov, ← run_zero, ← run_zero, h.mom_two 0 0 (by simpa using d)]; ring

/-- Second moment of the centred count in `N` consecutive sites. -/
lemma sum_cov_nonneg (h : HardCore X μ) (N : ℕ) :
    0 ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, cov X μ i j := by
  have := h.probability
  let p := runProb X μ 0
  have one (i : ℤ) : mom X μ {i} = p := by rw [← run_zero, h.mom_run]
  have int (i : ℤ) : Integrable (fun ω => ind X {i} ω) μ := h.integrable_ind _
  have pair (i j : ℤ) : ∫ ω, (ind X {i} ω - p) * (ind X {j} ω - p) ∂μ = cov X μ i j := by
    have e : (fun ω => (ind X {i} ω - p) * (ind X {j} ω - p)) =
        fun ω => ind X ({i} ∪ {j}) ω - p * ind X {i} ω - p * ind X {j} ω + p ^ 2 := by
      funext ω; rw [ind_union]; ring
    have i2 : Integrable (fun ω => ind X ({i} ∪ {j}) ω) μ := h.integrable_ind _
    rw [e, integral_add (by fun_prop) (by fun_prop), integral_sub (by fun_prop) (by fun_prop),
      integral_sub (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul,
      h.integral_ind, h.integral_ind, h.integral_ind, one, one, cov, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  have prod (i j : ℤ) : Integrable (fun ω => (ind X {i} ω - p) * (ind X {j} ω - p)) μ := by
    have e : (fun ω => (ind X {i} ω - p) * (ind X {j} ω - p)) =
        fun ω => ind X ({i} ∪ {j}) ω - p * ind X {i} ω - p * ind X {j} ω + p ^ 2 := by
      funext ω; rw [ind_union]; ring
    have i2 : Integrable (fun ω => ind X ({i} ∪ {j}) ω) μ := h.integrable_ind _
    rw [e]; fun_prop
  have sq : ∫ ω, (∑ i ∈ Finset.range N, (ind X {(i : ℤ)} ω - p)) ^ 2 ∂μ =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, cov X μ i j := by
    simp only [pow_two, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun (i : ℕ) _ => integrable_finsetSum _ fun (j : ℕ) _ => prod i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun (j : ℕ) _ => prod i j]
    exact Finset.sum_congr rfl fun j _ => pair i j
  rw [← sq]
  exact integral_nonneg fun ω => sq_nonneg _

lemma sum_cov (h : HardCore X μ) (M : ℕ) :
    ∑ i ∈ Finset.range (M + 2), ∑ j ∈ Finset.range (M + 2), cov X μ i j =
      ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, cov X μ i j +
        M * (runProb X μ 0 + 2 * runProb X μ 1 - 5 * runProb X μ 0 ^ 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have edge : ∑ i ∈ Finset.range (M + 2), cov X μ i ((M + 2 : ℕ) : ℤ) =
        runProb X μ 1 - 2 * runProb X μ 0 ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => ?_]
      · rw [show ((M + 2 : ℕ) : ℤ) = (M : ℤ) + 2 by push_cast; ring, h.cov_two,
          show (M : ℤ) + 2 = ((M + 1 : ℕ) : ℤ) + 1 by push_cast; ring, h.cov_one]
        ring
      · have := Finset.mem_range.mp hi
        exact h.cov_far (by push_cast; omega)
    have grow : ∑ i ∈ Finset.range (M + 2 + 1), ∑ j ∈ Finset.range (M + 2 + 1), cov X μ i j =
        ∑ i ∈ Finset.range (M + 2), ∑ j ∈ Finset.range (M + 2), cov X μ i j +
          2 * ∑ i ∈ Finset.range (M + 2), cov X μ i ((M + 2 : ℕ) : ℤ) +
          cov X μ ((M + 2 : ℕ) : ℤ) ((M + 2 : ℕ) : ℤ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => cov X μ ((M + 2 : ℕ) : ℤ) (j : ℕ))]
      simp only [Finset.sum_range_succ (fun j => cov X μ _ (j : ℕ)) (M + 2)]
      rw [Finset.sum_add_distrib]
      simp only [cov_comm ((M + 2 : ℕ) : ℤ)]
      ring
    rw [show M + 1 + 2 = M + 2 + 1 by ring, grow, ih, edge, h.cov_self]
    push_cast; ring

/-- The variance inequality `1 + 2a - 5p ≥ 0`, multiplied by the density. -/
theorem variance (h : HardCore X μ) :
    0 ≤ runProb X μ 0 + 2 * runProb X μ 1 - 5 * runProb X μ 0 ^ 2 := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨M, hM⟩ := exists_nat_gt
    ((∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, cov X μ i j) /
      -(runProb X μ 0 + 2 * runProb X μ 1 - 5 * runProb X μ 0 ^ 2))
  rw [div_lt_iff₀ (by linarith)] at hM
  have := h.sum_cov_nonneg (M + 2)
  rw [h.sum_cov] at this
  linarith

end HardCore
end Renewal
