import Renewal
import Renewal.Walk

/-! # The gap law of the paper and the moments of its one-sided renewal set -/

open MeasureTheory ProbabilityTheory

namespace Renewal

/-- The parameters for which all first-return coefficients are nonnegative. -/
structure Feasible (a p : ℝ) : Prop where
  pos : 0 < p
  nonneg : ∀ n, 0 ≤ gap a p n

variable {a p : ℝ}

/-- Summed form of the first-return recurrence. -/
lemma partial_sum (a p : ℝ) (n : ℕ) :
    gap a p (n + 3) + a * gap a p (n + 1) + p * ∑ k ∈ Finset.range (n + 1), gap a p k = p := by
  induction n with
  | zero => simp [gap]
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 + 3 = n + 4 by ring, step]
    rw [show n + 1 + 1 = n + 2 by ring]
    linear_combination ih

/-- The coefficients of `U`. -/
def pairProb (a p : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => a
  | _ + 3 => p

/-- The renewal equation `U = 1 + F U` for coefficients. -/
lemma renewal_equation (a p : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), gap a p k * pairProb a p (n - k) = pairProb a p n := by
  match n, hn with
  | 1, _ => simp [Finset.sum_range_succ, gap, pairProb]
  | 2, _ => simp [Finset.sum_range_succ, gap, pairProb]
  | m + 3, _ =>
    have h : ∑ k ∈ Finset.range (m + 1), gap a p k * pairProb a p (m + 3 - k) =
        p * ∑ k ∈ Finset.range (m + 1), gap a p k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.mp hk
      rw [show m + 3 - k = (m - k) + 3 by omega, pairProb]; ring
    rw [show m + 3 + 1 = m + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, h, show m + 3 - (m + 1) = 2 by omega,
      show m + 3 - (m + 1 + 1) = 1 by omega, show m + 3 - (m + 1 + 1 + 1) = 0 by omega]
    simp only [pairProb]
    linear_combination partial_sum a p m

namespace Feasible

lemma a_nonneg (h : Feasible a p) : 0 ≤ a := by simpa [gap] using h.nonneg 2

lemma pairProb_nonneg (h : Feasible a p) (n : ℕ) : 0 ≤ pairProb a p n := by
  match n with
  | 0 => exact zero_le_one
  | 1 => exact le_rfl
  | 2 => exact h.a_nonneg
  | _ + 3 => exact h.pos.le

/-- The first-return coefficients sum to one. -/
lemma hasSum (h : Feasible a p) : HasSum (gap a p) 1 := by
  have bound (n : ℕ) : ∑ k ∈ Finset.range n, gap a p k ≤ 1 := by
    have mono : ∑ k ∈ Finset.range n, gap a p k ≤ ∑ k ∈ Finset.range (n + 1), gap a p k := by
      rw [Finset.sum_range_succ]; linarith [h.nonneg n]
    have e := partial_sum a p n
    have := mul_nonneg h.a_nonneg (h.nonneg (n + 1))
    have := h.nonneg (n + 3)
    refine mono.trans (le_of_mul_le_mul_left ?_ h.pos)
    linarith
  have s : Summable (gap a p) := summable_of_sum_range_le h.nonneg bound
  have z := s.tendsto_atTop_zero
  have l1 : Filter.Tendsto (fun n => p * ∑ k ∈ Finset.range (n + 1), gap a p k) Filter.atTop
      (nhds (p * ∑' k, gap a p k)) :=
    ((Filter.tendsto_add_atTop_iff_nat 1).mpr s.hasSum.tendsto_sum_nat).const_mul p
  have l2 : Filter.Tendsto (fun n => p * ∑ k ∈ Finset.range (n + 1), gap a p k) Filter.atTop
      (nhds p) := by
    have e (n : ℕ) : p * ∑ k ∈ Finset.range (n + 1), gap a p k =
        p - gap a p (n + 3) - a * gap a p (n + 1) := by linear_combination partial_sum a p n
    simp only [e]
    have z3 := (Filter.tendsto_add_atTop_iff_nat 3).mpr z
    have z1 := ((Filter.tendsto_add_atTop_iff_nat 1).mpr z).const_mul a
    simpa using (tendsto_const_nhds.sub z3).sub z1
  have t : ∑' k, gap a p k = 1 := by
    have := tendsto_nhds_unique l1 l2
    exact mul_left_cancel₀ h.pos.ne' (by rw [this, mul_one])
  exact t ▸ s.hasSum

end Feasible

/-- The law with mass `gap a p n` at `n`. -/
noncomputable def gapLaw (a p : ℝ) : Measure ℕ :=
  Measure.sum fun n => ENNReal.ofReal (gap a p n) • Measure.dirac n

lemma gapLaw_singleton (a p : ℝ) (n : ℕ) : gapLaw a p {n} = ENNReal.ofReal (gap a p n) := by
  rw [gapLaw, Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n]
  · simp
  · intro m hm
    simp [hm]

lemma Feasible.probability (h : Feasible a p) : IsProbabilityMeasure (gapLaw a p) := by
  refine ⟨?_⟩
  rw [gapLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg h.nonneg h.hasSum.summable, h.hasSum.tsum_eq,
    ENNReal.ofReal_one]

/-- The renewal set with this gap law has the prescribed pair probabilities. -/
lemma Feasible.hit (h : Feasible a p) (n : ℕ) :
    haveI := h.probability
    hit (gapLaw a p) n = ENNReal.ofReal (pairProb a p n) := by
  have := h.probability
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [hit_zero]; simp [pairProb]
    · rw [hit_step _ hn, ← renewal_equation a p hn, ENNReal.ofReal_sum_of_nonneg fun k _ =>
        mul_nonneg (h.nonneg k) (h.pairProb_nonneg _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [gapLaw_singleton, ENNReal.ofReal_mul (h.nonneg k)]
      rcases eq_or_ne k 0 with rfl | hk
      · simp [gap]
      · rw [ih (n - k) (by omega)]

/-- Moments of the one-sided renewal set. -/
theorem Feasible.walk_moment (h : Feasible a p) (T : Finset ℤ) (hT : ∀ i ∈ T, 0 < i) :
    p * (walk (gapLaw a p)).real {g | ∀ i ∈ T, points g i.toNat = true} =
      moment a p (insert 0 T) := by
  have := h.probability
  have z : gapLaw a p {0} = 0 := by rw [gapLaw_singleton]; simp [gap]
  suffices ∀ (n : ℕ) (T : Finset ℤ), T.card = n → (∀ i ∈ T, 0 < i) →
      p * (walk (gapLaw a p)).real {g | ∀ i ∈ T, points g i.toNat = true} =
        moment a p (insert 0 T) from this _ T rfl hT
  intro n
  induction n with
  | zero =>
    intro T hT _
    rw [Finset.card_eq_zero.mp hT]
    simp [moment, factor]
  | succ n ih =>
    intro T hT pos
    have ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj, hl⟩ : ∃ j ∈ T, ∀ t ∈ T, j ≤ t := ⟨T.min' ne, T.min'_mem ne, fun t => T.min'_le t⟩
    have pj := pos j hj
    let R := translate (-j) (T.erase j)
    have cR : R.card = n := by
      simp only [R, translate, Finset.card_map, Finset.card_erase_of_mem hj, hT]; rfl
    have pR : ∀ i ∈ R, 0 < i := fun i hi => by
      simp only [R, mem_translate, sub_neg_eq_add, Finset.mem_erase] at hi
      have := hl _ hi.2; omega
    have eR : insert 0 R = translate (-j) T := by
      ext i
      simp only [R, Finset.mem_insert, mem_translate, sub_neg_eq_add, Finset.mem_erase]
      constructor
      · rintro (rfl | H)
        · simpa using hj
        · exact H.2
      · intro H
        by_cases hi : i = 0
        · exact .inl hi
        · exact .inr ⟨by omega, H⟩
    let B : Set (ℕ → Bool) := {y | ∀ i ∈ R, y i.toNat = true}
    have mB : MeasurableSet B := by
      have : B = ones (R.image Int.toNat) := by ext y; simp [B, ones]
      rw [this]; exact measurableSet_ones _
    have ev : {g | ∀ i ∈ T, points g i.toNat = true} = from' B j.toNat := by
      ext g
      simp only [from', B, Set.mem_ofPred_eq]
      constructor
      · intro H
        refine ⟨H j hj, fun i hi => ?_⟩
        have p0 := pR i hi
        simp only [R, mem_translate, sub_neg_eq_add, Finset.mem_erase] at hi
        rw [show j.toNat + i.toNat = (i + j).toNat by omega]
        exact H _ hi.2
      · rintro ⟨H1, H2⟩ i hi
        by_cases e : i = j
        · exact e ▸ H1
        · have := hl i hi
          have := H2 (i - j) (by
            simp only [R, mem_translate, sub_neg_eq_add, Finset.mem_erase]
            exact ⟨by omega, by simpa using hi⟩)
          rwa [show j.toNat + (i - j).toNat = i.toNat by omega] at this
    have reg := congrArg ENNReal.toReal (regeneration (gapLaw a p) z mB j.toNat)
    rw [ENNReal.toReal_mul, h.hit, ENNReal.toReal_ofReal (h.pairProb_nonneg _)] at reg
    have low := ih R cR pR
    rw [eR, moment_translate] at low
    rw [moment_insert (fun s hs => pos s hs), ev, Measure.real, reg]
    have w : pairProb a p j.toNat = factor a p T 0 := by
      rcases (by omega : j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | h3
      · simp [factor, pairProb, hj]
      · have : (1 : ℤ) ∉ T := fun H => by have := hl 1 H; omega
        simp [factor, pairProb, hj, this]
      · have h1 : (1 : ℤ) ∉ T := fun H => by have := hl 1 H; omega
        have h2 : (2 : ℤ) ∉ T := fun H => by have := hl 2 H; omega
        rw [show j.toNat = (j - 3).toNat + 3 by omega]
        simp [factor, pairProb, h1, h2]
    rw [w, ← low]
    simp only [Measure.real, B, Set.mem_ofPred_eq]
    ring

end Renewal
