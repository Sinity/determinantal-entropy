import Mathlib.Data.Nat.Nth
import Mathlib.Probability.IdentDistrib

/-! # The processes of the renewal paper

A random subset of the integers is given by its indicators `X i : Ω → Bool`.
These are the definitions of Section 1 of the paper. -/

open MeasureTheory ProbabilityTheory

namespace Renewal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A stationary two-dependent hard-core process on the integers. -/
structure HardCore (X : ℤ → Ω → Bool) (μ : Measure Ω) : Prop where
  probability : IsProbabilityMeasure μ
  measurable : ∀ i, Measurable (X i)
  /-- All translates have the same law. -/
  stationary : ∀ k : ℤ, μ.map (fun ω i => X (i + k) ω) = μ.map (fun ω i => X i ω)
  /-- No two consecutive points. -/
  exclusion : ∀ i, ∀ᵐ ω ∂μ, ¬ (X i ω = true ∧ X (i + 1) ω = true)
  /-- The families on any two sets at mutual distance at least three are independent. -/
  independent : ∀ S T : Set ℤ, (∀ s ∈ S, ∀ t ∈ T, 3 ≤ |s - t|) →
    IndepFun (fun ω (s : S) => X s ω) (fun ω (t : T) => X t ω) μ

/-- The density, the probability of a point at the origin. -/
noncomputable def density (X : ℤ → Ω → Bool) (μ : Measure Ω) : ℝ := μ.real {ω | X 0 ω = true}

/-- The law conditional on a point at the origin. -/
noncomputable def palm (X : ℤ → Ω → Bool) (μ : Measure Ω) : Measure Ω := μ[|{ω | X 0 ω = true}]

/-- The successive gaps of a one-sided configuration. `Nat.nth` lists its points in increasing
order. A gap is zero if there is no further point. -/
noncomputable def gaps (y : ℕ → Bool) (k : ℕ) : ℕ :=
  Nat.nth (fun n => y n = true) (k + 1) - Nat.nth (fun n => y n = true) k

/-- The `k`-th gap to the right of the origin, from `k = 0`. -/
noncomputable def spacing (X : ℤ → Ω → Bool) (k : ℕ) (ω : Ω) : ℕ := gaps (fun n : ℕ => X n ω) k

/-- A renewal. Conditional on a point at the origin, the successive gaps to the right are
independent with a common distribution. -/
structure IsRenewal (X : ℤ → Ω → Bool) (μ : Measure Ω) : Prop extends HardCore X μ where
  positive : 0 < density X μ
  independent_gaps : iIndepFun (spacing X) (palm X μ)
  identical_gaps : ∀ k, IdentDistrib (spacing X k) (spacing X 0) (palm X μ) (palm X μ)

/-! ## Measurability of the gaps -/

lemma nth_fiber (y : ℕ → Bool) (k m : ℕ) :
    Nat.nth (fun n => y n = true) k = m ↔
      (y m = true ∧ Nat.count (fun n => y n = true) m = k) ∨
        (m = 0 ∧ ∀ n, ¬ (y n = true ∧ Nat.count (fun n => y n = true) n = k)) := by
  constructor
  · intro h
    by_cases H : ∃ n, y n = true ∧ Nat.count (fun n => y n = true) n = k
    · obtain ⟨n, hn, hk⟩ := H
      have : Nat.nth (fun n => y n = true) k = n := by rw [← hk]; exact Nat.nth_count (p := fun n => y n = true) hn
      left
      rw [← h, this]
      exact ⟨hn, hk⟩
    · refine .inr ⟨?_, fun n hn => H ⟨n, hn⟩⟩
      by_contra hm
      have hne : Nat.nth (fun n => y n = true) k ≠ 0 := h ▸ hm
      refine H ⟨m, ?_, ?_⟩
      · exact h ▸ Nat.nth_mem_of_ne_zero hne
      · rw [← h]
        refine Nat.count_nth fun hf => ?_
        by_contra hc
        exact hne (Nat.nth_of_card_le hf (not_lt.mp hc))
  · rintro (⟨h1, h2⟩ | ⟨rfl, h⟩)
    · rw [← h2]; exact Nat.nth_count (p := fun n => y n = true) h1
    · by_contra hne
      refine h _ ⟨Nat.nth_mem_of_ne_zero hne, Nat.count_nth fun hf => ?_⟩
      by_contra hc
      exact hne (Nat.nth_of_card_le hf (not_lt.mp hc))

lemma measurable_count (m : ℕ) :
    Measurable fun y : ℕ → Bool => Nat.count (fun n => y n = true) m := by
  have : (fun y : ℕ → Bool => Nat.count (fun n => y n = true) m) =
      fun y => ∑ n ∈ Finset.range m, if y n = true then 1 else 0 := by
    funext y
    rw [Nat.count_eq_card_filter_range, Finset.card_filter]
  rw [this]
  exact Finset.measurable_fun_sum _ fun n _ => (measurable_of_countable fun b : Bool => if b = true then 1 else 0).comp
    (measurable_pi_apply n)

lemma measurable_nth (k : ℕ) :
    Measurable fun y : ℕ → Bool => Nat.nth (fun n => y n = true) k := by
  have bit (n : ℕ) : MeasurableSet {y : ℕ → Bool | y n = true} :=
    (show Measurable fun y : ℕ → Bool => y n from measurable_pi_apply n)
      (measurableSet_singleton true)
  have cnt (n : ℕ) : MeasurableSet {y : ℕ → Bool | Nat.count (fun n => y n = true) n = k} :=
    measurable_count n (measurableSet_singleton k)
  refine measurable_to_countable' fun m => ?_
  have : (fun y : ℕ → Bool => Nat.nth (fun n => y n = true) k) ⁻¹' {m} =
      ({y | y m = true} ∩ {y | Nat.count (fun n => y n = true) m = k}) ∪
        ({y | m = 0} ∩ ⋂ n, ({y | y n = true} ∩ {y | Nat.count (fun n => y n = true) n = k})ᶜ) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, nth_fiber, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
  rw [this]
  exact ((bit m).inter (cnt m)).union ((MeasurableSet.const _).inter
    (MeasurableSet.iInter fun n => ((bit n).inter (cnt n)).compl))

lemma measurable_gaps (k : ℕ) : Measurable fun y : ℕ → Bool => gaps y k :=
  (measurable_nth (k + 1)).sub (measurable_nth k)

lemma measurable_spacing {X : ℤ → Ω → Bool} (h : ∀ i, Measurable (X i)) (k : ℕ) :
    Measurable (spacing X k) :=
  (measurable_gaps k).comp
    (show Measurable fun ω (n : ℕ) => X n ω from Measurable.of_eval fun n => h n)

end Renewal
