import Renewal
import Renewal.Six
import Renewal.Variance

/-! # The density bound and rigidity

The renewal hypothesis enters only through one inequality for the probabilities of the runs `{0,2,4}`
or `{0,2,4,6}`. Either one suffices. -/

open MeasureTheory ProbabilityTheory

namespace Renewal

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → Bool} {μ : Measure Ω}

/-- Three points, or four points, at successive distances two are no more likely than in a renewal
with the same probabilities of `{0}` and `{0,2}`. -/
def Short (X : ℤ → Ω → Bool) (μ : Measure Ω) : Prop :=
  runProb X μ 2 * runProb X μ 0 ≤ runProb X μ 1 ^ 2 ∨
    runProb X μ 3 * runProb X μ 0 ^ 2 ≤ runProb X μ 1 ^ 3

/-- The algebraic conditions of the paper, for the conditional probability `a` of a point at two. -/
theorem HardCore.necessary (h : HardCore X μ) (hp : 1 / 3 ≤ runProb X μ 0) (s : Short X μ) :
    Necessary (runProb X μ 1 / runProb X μ 0) (runProb X μ 0) := by
  have v := h.variance
  have f5 := h.five
  have f6 := (h.six 0).1
  have f7 := h.seven 0
  have n6 := h.six_neighbours
  have n7 := h.seven 1
  norm_num at f6 f7 n7
  unfold Short at s
  set p := runProb X μ 0
  have pos : 0 < p := by linarith
  set a := runProb X μ 1 / p with ha
  have r1 : runProb X μ 1 = p * a := by rw [ha]; field_simp
  rw [r1] at v f5 f6 f7 n6 n7 s
  have ga : 0 ≤ 1 - 2 * a := by
    refine nonneg_of_mul_nonneg_right (a := p ^ 2) ?_ (by positivity)
    linarith
  have va : 0 ≤ 1 + 2 * a - 5 * p := by
    refine nonneg_of_mul_nonneg_right ?_ pos
    linarith
  have goal : 0 ≤ p ^ 2 * (p * (1 - 2 * a) - p ^ 2 + a ^ 3) ∧
      0 ≤ p ^ 3 * (1 - 2 * a - 2 * p + 3 * a ^ 2) := by
    rcases s with s | s
    · have r2 : runProb X μ 2 ≤ p * a ^ 2 := le_of_mul_le_mul_right (by linarith) pos
      constructor
      · have t := mul_le_mul_of_nonneg_right r2 (show 0 ≤ p - p ^ 2 + p * a by
          linarith [mul_nonneg pos.le (show 0 ≤ 1 - p + a by linarith)])
        have := mul_nonneg (show 0 ≤ 3 * p - 1 by linarith) f6
        linarith
      · have t := mul_le_mul_of_nonneg_left r2 (show 0 ≤ p ^ 2 by positivity)
        have := mul_nonneg pos.le f7
        linarith
    · have r3 : runProb X μ 3 ≤ p * a ^ 3 :=
        le_of_mul_le_mul_right (by linarith) (show 0 < p ^ 2 by positivity)
      constructor
      · have t := mul_le_mul_of_nonneg_left r3 pos.le
        have := mul_nonneg pos.le f6
        linarith
      · have t := mul_le_mul_of_nonneg_left r3 (show 0 ≤ p ^ 2 by positivity)
        have c := mul_nonneg (mul_nonneg pos.le ga) f7
        have d := mul_nonneg pos.le n7
        linarith
  refine ⟨va, mul_nonneg pos.le ga, ?_, mul_nonneg pos.le ?_⟩
  · exact nonneg_of_mul_nonneg_right goal.1 (by positivity)
  · exact nonneg_of_mul_nonneg_right goal.2 (by positivity)

/-- The bound of Theorem 1 for every stationary two-dependent hard-core process in which three or
four points at successive distances two are no more likely than in a renewal. -/
theorem HardCore.bound (h : HardCore X μ) (s : Short X μ) {α : ℝ} (r : Root α) :
    runProb X μ 0 ≤ P α := by
  have low := (bounds r).1
  rcases le_total (1 / 3) (runProb X μ 0) with hp | hp
  · exact (sharp r (h.necessary hp s)).1
  · linarith

/-- At the maximal density all moments are those of the paper. -/
theorem HardCore.rigid (h : HardCore X μ) (s : Short X μ) {α : ℝ} (r : Root α)
    (e : runProb X μ 0 = P α) (S : Finset ℤ) : mom X μ S = moment α (P α) S := by
  have low := (bounds r).1
  have hp : 0 < P α := by linarith
  have a := (sharp r (h.necessary (by linarith) s)).2 e
  rw [e] at a
  have r1 : runProb X μ 1 = P α * α := by rw [(div_eq_iff hp.ne').mp a, mul_comm]
  have act := active r
  have tight : 1 - 2 * α - 2 * P α + 3 * α ^ 2 = 0 := by unfold P; ring
  have f6 := (h.six 0).1
  have f7 := h.seven 0
  have n6 := h.six_neighbours
  have n7 := h.seven 1
  norm_num at f6 f7 n7
  unfold Short at s
  rw [e, r1] at f6 f7 n6 n7 s
  have l2 : P α * α ^ 2 ≤ runProb X μ 2 := by
    refine le_of_mul_le_mul_left ?_ hp
    have t : P α ^ 2 * (1 - 2 * α - 2 * P α + 3 * α ^ 2) = 0 := by rw [tight, mul_zero]
    linarith
  have l3 : P α * α ^ 3 ≤ runProb X μ 3 := by
    have t : P α * (P α * (1 - 2 * α) - P α ^ 2 + α ^ 3) = 0 := by rw [act, mul_zero]
    linarith
  have both : runProb X μ 2 = P α * α ^ 2 ∧ runProb X μ 3 = P α * α ^ 3 := by
    rcases s with s | s
    · have r2 : runProb X μ 2 = P α * α ^ 2 :=
        le_antisymm (le_of_mul_le_mul_right (by linarith) hp) l2
      refine ⟨r2, le_antisymm ?_ l3⟩
      rw [r2] at n6
      have t : P α ^ 2 * (P α * (1 - 2 * α) - P α ^ 2 + α ^ 3) = 0 := by rw [act, mul_zero]
      have z : (3 * P α - 1) * (runProb X μ 3 - P α * α ^ 3) ≤ (3 * P α - 1) * 0 := by
        have w : (3 * P α - 1) * (P α * (P α * (1 - 2 * α) - P α ^ 2 + α ^ 3)) = 0 := by
          rw [act, mul_zero, mul_zero]
        linarith
      linarith [le_of_mul_le_mul_left z (by linarith)]
    · have r3 : runProb X μ 3 = P α * α ^ 3 :=
        le_antisymm (le_of_mul_le_mul_right (by linarith) (pow_pos hp 2)) l3
      refine ⟨le_antisymm ?_ l2, r3⟩
      rw [r3] at n7
      have t : P α ^ 2 * (1 - 2 * α - 2 * P α + 3 * α ^ 2) = 0 := by rw [tight, mul_zero]
      have t' : P α ^ 2 * α * (1 - 2 * α - 2 * P α + 3 * α ^ 2) = 0 := by rw [tight, mul_zero]
      refine le_of_mul_le_mul_left (a := P α * (1 - 2 * α)) ?_
        (mul_pos hp (by linarith [r.2.1]))
      linarith
  obtain ⟨r2, r3⟩ := both
  have step (k : ℕ) : runProb X μ (k + 3) = runProb X μ (k + 1) * P α +
      runProb X μ k * (P α ^ 2 + P α * α - P α) := by
    obtain ⟨l, u⟩ := h.six k
    rw [e, r1, r3] at u
    rw [e, r1] at l
    have z : P α ^ 2 - 2 * P α * (P α * α) - P α ^ 3 + P α * α ^ 3 = 0 := by
      linear_combination P α * act
    rw [z] at u
    linarith [le_antisymm u l]
  have all (k : ℕ) : runProb X μ k = P α * α ^ k ∧ runProb X μ (k + 1) = P α * α ^ (k + 1) ∧
      runProb X μ (k + 2) = P α * α ^ (k + 2) := by
    induction k with
    | zero => exact ⟨by simp [e], by simp [r1], r2⟩
    | succ k ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      rw [show k + 1 + 2 = k + 3 by ring, step, ih.1, ih.2.1]
      linear_combination -(P α * α ^ k) * act
  exact h.mom_eq (fun k => (all k).1) S

end Renewal
