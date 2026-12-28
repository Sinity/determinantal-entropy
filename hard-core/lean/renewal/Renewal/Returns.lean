import Renewal.Necessity

/-! # Gaps of lengths five and seven -/

open MeasureTheory ProbabilityTheory

namespace Renewal

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → Bool} {μ : Measure Ω}

/-- Probability of `k + 1` points at the sites `0, 2, …, 2k`. -/
noncomputable def runProb (X : ℤ → Ω → Bool) (μ : Measure Ω) (k : ℕ) : ℝ := mom X μ (run 0 k)

namespace HardCore

lemma mom_run (h : HardCore X μ) (i : ℤ) (k : ℕ) : mom X μ (run i k) = runProb X μ k := by
  rw [run_translate, h.mom_translate, runProb]

lemma mom_two (h : HardCore X μ) {i j : ℤ} (k l : ℕ) (d : i + 2 * k + 3 ≤ j) :
    mom X μ (run i k ∪ run j l) = runProb X μ k * runProb X μ l := by
  rw [h.mom_union, h.mom_run, h.mom_run]
  intro s hs t ht
  simp only [mem_run] at hs ht
  rw [le_abs]; right; omega

lemma mom_three (h : HardCore X μ) {i j n : ℤ} (k l m : ℕ) (d : i + 2 * k + 3 ≤ j)
    (e : j + 2 * l + 3 ≤ n) :
    mom X μ (run i k ∪ run j l ∪ run n m) = runProb X μ k * runProb X μ l * runProb X μ m := by
  rw [h.mom_union, h.mom_two k l d, h.mom_run]
  intro s hs t ht
  simp only [Finset.mem_union, mem_run] at hs ht
  rw [le_abs]; right; omega

/-- A gap of length five has nonnegative probability. -/
lemma five (h : HardCore X μ) :
    0 ≤ runProb X μ 0 ^ 2 - 2 * runProb X μ 0 * runProb X μ 1 := by
  have e1 : ({0, 5} : Finset ℤ) = run 0 0 ∪ run 5 0 := by ext x; simp; omega
  have e2 : ({0, 2, 5} : Finset ℤ) = run 0 1 ∪ run 5 0 := by ext x; simp; omega
  have e3 : ({0, 3, 5} : Finset ℤ) = run 0 0 ∪ run 3 1 := by ext x; simp; omega
  have key : 0 ≤ ∫ ω, (ind X {0, 5} ω - ind X {0, 2, 5} ω - ind X {0, 3, 5} ω) ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [h.exclusion 2] with ω h2
    norm_num at h2
    simp only [ind, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Pi.zero_apply]
    cases X 0 ω <;> cases x2 : X 2 ω <;> cases x3 : X 3 ω <;> cases X 5 ω <;> simp_all
  have i (S : Finset ℤ) := h.integrable_ind S
  rw [integral_sub (by fun_prop) (i _), integral_sub (i _) (i _)] at key
  simp only [h.integral_ind] at key
  rw [e1, e2, e3, h.mom_two 0 0 (by norm_num), h.mom_two 1 0 (by norm_num),
    h.mom_two 0 1 (by norm_num)] at key
  linarith

lemma seven_pointwise (h : HardCore X μ) : ∀ᵐ ω ∂μ, 0 ≤ ind X {7} ω - ind X {2, 7} ω -
    ind X {3, 7} ω - ind X {4, 7} ω - ind X {5, 7} ω + ind X {2, 4, 7} ω + ind X {2, 5, 7} ω +
    ind X {3, 5, 7} ω := by
  filter_upwards [h.exclusion 2, h.exclusion 3, h.exclusion 4] with ω h2 h3 h4
  norm_num at h2 h3 h4
  simp only [ind, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  cases X 7 ω <;> cases x2 : X 2 ω <;> cases x3 : X 3 ω <;> cases x4 : X 4 ω <;>
    cases x5 : X 5 ω <;> simp_all

/-- Gaps of length seven after a run of `k + 1` points. -/
lemma seven (h : HardCore X μ) (k : ℕ) :
    0 ≤ runProb X μ k * runProb X μ 0 - runProb X μ (k + 1) * runProb X μ 0 -
      2 * runProb X μ k * runProb X μ 0 ^ 2 - runProb X μ k * runProb X μ 1 +
      runProb X μ (k + 2) * runProb X μ 0 + runProb X μ (k + 1) * runProb X μ 1 +
      runProb X μ k * runProb X μ 2 := by
  let T := run (-2 * k) k
  have e1 : T ∪ {7} = run (-2 * k) k ∪ run 7 0 := by ext x; simp [T]; omega
  have e2 : T ∪ {2, 7} = run (-2 * k) (k + 1) ∪ run 7 0 := by ext x; simp [T]; omega
  have e3 : T ∪ {3, 7} = run (-2 * k) k ∪ run 3 0 ∪ run 7 0 := by ext x; simp [T]; omega
  have e4 : T ∪ {4, 7} = run (-2 * k) k ∪ run 4 0 ∪ run 7 0 := by ext x; simp [T]; omega
  have e5 : T ∪ {5, 7} = run (-2 * k) k ∪ run 5 1 := by ext x; simp [T]; omega
  have e6 : T ∪ {2, 4, 7} = run (-2 * k) (k + 2) ∪ run 7 0 := by ext x; simp [T]; omega
  have e7 : T ∪ {2, 5, 7} = run (-2 * k) (k + 1) ∪ run 5 1 := by ext x; simp [T]; omega
  have e8 : T ∪ {3, 5, 7} = run (-2 * k) k ∪ run 3 2 := by ext x; simp [T]; omega
  have key : 0 ≤ ∫ ω, (ind X (T ∪ {7}) ω - ind X (T ∪ {2, 7}) ω - ind X (T ∪ {3, 7}) ω -
      ind X (T ∪ {4, 7}) ω - ind X (T ∪ {5, 7}) ω + ind X (T ∪ {2, 4, 7}) ω +
      ind X (T ∪ {2, 5, 7}) ω + ind X (T ∪ {3, 5, 7}) ω) ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [h.seven_pointwise] with ω this
    simp only [ind_union, Pi.zero_apply]
    linarith [mul_nonneg (ind_nonneg (X := X) T ω) this]
  have i (S : Finset ℤ) := h.integrable_ind S
  rw [integral_add (by fun_prop) (i _), integral_add (by fun_prop) (i _),
    integral_add (by fun_prop) (i _), integral_sub (by fun_prop) (i _),
    integral_sub (by fun_prop) (i _), integral_sub (by fun_prop) (i _),
    integral_sub (i _) (i _)] at key
  simp only [h.integral_ind] at key
  rw [e1, e2, e3, e4, e5, e6, e7, e8, h.mom_two k 0 (by omega), h.mom_two (k + 1) 0 (by omega),
    h.mom_three k 0 0 (by omega) (by omega), h.mom_three k 0 0 (by omega) (by omega),
    h.mom_two k 1 (by omega), h.mom_two (k + 2) 0 (by omega), h.mom_two (k + 1) 1 (by omega),
    h.mom_two k 2 (by omega)] at key
  linarith

end HardCore
end Renewal
