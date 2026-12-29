import Density30.Thinning
import Density30.Certificate3
import MixedLaw

/-! # The upper bound at range three

A three-dependent process of density `2/5` would satisfy `Three.Masks`. By thinning a denser one
would give such a process too. The mask and word events are those of `MixedEvents`. -/

open MeasureTheory ProbabilityTheory
open Renewal (mom maskSites mixedEvent wordEvent maskSites_translate maskSites_append
  maskSites_snoc maskSites_bounds mixedEvent_one mixedEvent_split mixedEvent_disjoint)

namespace Density30

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → Bool} {μ : Measure Ω}

theorem measurableSet_wordEvent (hX : ∀ i, Measurable (X i)) (i : ℤ) (w : List Bool) :
    MeasurableSet (wordEvent X i w) := by
  induction w generalizing i with
  | nil => exact MeasurableSet.univ
  | cons b w ih => exact (hX i (measurableSet_singleton b)).inter (ih (i + 1))

theorem measurableSet_mixedEvent (hX : ∀ i, Measurable (X i)) (v w : List Bool) :
    MeasurableSet (mixedEvent X v w) :=
  ((measurable_family hX) (Renewal.measurableSet_ones _)).inter (measurableSet_wordEvent hX _ _)

/-- The inclusion and exclusion sum is the probability of the event. -/
theorem word_eq [IsProbabilityMeasure μ] (hX : ∀ i, Measurable (X i)) (v w : List Bool) :
    Three.word (fun v => mom X μ (maskSites 0 v)) v w = μ.real (mixedEvent X v w) := by
  induction w generalizing v with
  | nil => simp [Three.word, mixedEvent, wordEvent, mom]
  | cons b w ih =>
    cases b
    · rw [Three.word, ih, ih, ← mixedEvent_split, ← mixedEvent_one,
        measureReal_union (mixedEvent_disjoint X v w) (measurableSet_mixedEvent hX _ _)]
      ring
    · rw [Three.word, ih, mixedEvent_one]

/-- The mask probabilities of a three-dependent process of density `2/5`. -/
theorem HardCore.masks (h : HardCore 3 X μ) (hd : μ.real {ω | X 0 ω = true} = 2 / 5) :
    Three.Masks fun v => mom X μ (maskSites 0 v) := by
  have := h.probability
  have move (t : ℤ) (v : List Bool) : mom X μ (maskSites t v) = mom X μ (maskSites 0 v) := by
    rw [maskSites_translate, h.mom_translate]
  exact {
    nonneg := fun _ => measureReal_nonneg
    le_one := fun _ => measureReal_le_one
    nil := mom_empty
    first := fun v => move 1 v
    last := fun v => by simp [maskSites_snoc]
    adjacent := fun u v => by
      simp only [maskSites_append, maskSites]
      apply h.mom_adjacent (i := (0 + u.length : ℤ))
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    gap := fun u v => by
      simp only [maskSites_append, maskSites]
      rw [h.mom_union, move (0 + u.length + 1 + 1 + 1) v]
      intro s hs t ht
      have := maskSites_bounds hs
      have := maskSites_bounds ht
      rw [lt_abs]; right; push_cast; omega
    density := by simpa [maskSites, mom] using hd
    word_nonneg := fun w => by rw [word_eq h.measurable]; exact measureReal_nonneg }

/-- The maximum at range three is below `2/5`. -/
theorem M_three_lt : M 3 < 2 / 5 := by
  by_contra hle
  obtain ⟨Ω, _, X, μ, h, hd⟩ :=
    densities_lower.{0} (isGreatest_M 3).1 (by norm_num : (0 : ℝ) ≤ 2 / 5) (not_lt.mp hle)
  exact Three.not_masks _ (h.masks hd)

end Density30
