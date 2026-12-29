import MixedEvents
import RealEmbed
import Renewal.Necessity

/-!
# From a stationary two-dependent hard-core process to the finite word identities

We use the all-one probabilities in Renewal.Necessity. The hypotheses here concern
the original process only. Neither conditioning on a point nor a gap law is needed.
-/

open MeasureTheory

namespace Renewal

variable {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → Bool) (μ : Measure Ω)

/-- Probability of inclusion at the required sites of v followed by the exact word w. -/
noncomputable def mixed (v w : List Bool) : ℝ := μ.real (mixedEvent X v w)

theorem mixed_eq (v w : List Bool) :
    mixed X μ v w = μ.real {ω |
      (∀ j : ℕ, v[j]? = some true → X j ω = true) ∧
      ∀ (k : ℕ) (b : Bool), w[k]? = some b → X ((v.length : ℤ) + k) ω = b} := by
  unfold mixed
  apply congrArg μ.real
  exact Set.ext fun _ => mem_mixedEvent X

theorem I_mixed (v : List Bool) :
    Finite28.I (mixed X μ) v = mom X μ (maskSites 0 v) := by
  simp only [Finite28.I, mixed, mixedEvent, wordEvent, Set.inter_univ, mom]

theorem mixed_density :
    Finite28.I (mixed X μ) [true] = density X μ := by
  simp [I_mixed, maskSites, mom, density]

theorem mixed_target :
    Finite28.I (mixed X μ) [true] = Finite28.realEmbed.q Finite28.p ↔
      density X μ = 305026 / 843779 := by
  rw [mixed_density, Finite28.realEmbed_p]

theorem maskSites_translate (k : ℤ) (v : List Bool) :
    maskSites k v = translate k (maskSites 0 v) := by
  ext n
  rw [mem_translate, mem_maskSites, mem_maskSites]
  exact exists_congr fun j => and_congr_right fun _ => by omega

namespace HardCore

variable {X μ}

theorem measurableSet_wordEvent (h : HardCore X μ) (i : ℤ) (w : List Bool) :
    MeasurableSet (wordEvent X i w) := by
  induction w generalizing i with
  | nil => exact MeasurableSet.univ
  | cons b w ih =>
    exact (h.measurable i (measurableSet_singleton b)).inter (ih (i + 1))

theorem measurableSet_mixedEvent (h : HardCore X μ) (v w : List Bool) :
    MeasurableSet (mixedEvent X v w) :=
  (h.measurableSet_event _).inter (h.measurableSet_wordEvent _ _)

theorem maskMoment_translate (h : HardCore X μ) (k : ℤ) (v : List Bool) :
    mom X μ (maskSites k v) = mom X μ (maskSites 0 v) := by
  rw [maskSites_translate, h.mom_translate]

/-- Every mixed cylinder identity holds at every length, even for empty blocks. -/
theorem mixedLaw (h : HardCore X μ) : Finite28.Law (mixed X μ) where
  nonneg _ _ := measureReal_nonneg
  one v w := congrArg μ.real (mixedEvent_one X v w)
  split v w := by
    have := h.probability
    unfold mixed
    rw [← measureReal_union (mixedEvent_disjoint X v w)
        (h.measurableSet_mixedEvent v (true :: w)), mixedEvent_split]
  norm := by rw [I_mixed]; exact h.mom_empty
  initial v := by
    rw [I_mixed, I_mixed]
    exact h.maskMoment_translate 1 v
  final v := by simp [I_mixed, maskSites_snoc]
  adjacent u v := by
    simp only [I_mixed, List.append_assoc, List.cons_append, List.nil_append,
      maskSites_append, zero_add, maskSites]
    apply h.mom_adjacent (i := (u.length : ℤ))
    · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  gap u v := by
    simp only [I_mixed, List.append_assoc, List.cons_append, List.nil_append,
      maskSites_append, zero_add, maskSites]
    -- The left block ends before |u|. The right block starts at |u| + 2.
    have far : ∀ s ∈ maskSites 0 u, ∀ t ∈ maskSites (u.length + 1 + 1 : ℤ) v,
        3 ≤ |s - t| := by
      intro s hs t ht
      have := maskSites_bounds hs
      have := maskSites_bounds ht
      rw [le_abs]; right; omega
    rw [h.mom_union far, h.maskMoment_translate (u.length + 1 + 1 : ℤ) v]
  free u v := by
    have := h.probability
    simp only [I_mixed, List.append_assoc, List.cons_append, List.nil_append,
      maskSites_append, zero_add, maskSites, Finset.union_insert, mom]
    exact measureReal_mono fun _ H i hi => H i (Finset.mem_insert_of_mem hi)

end HardCore

#print axioms mixed_eq
#print axioms mixed_density
#print axioms mixed_target
#print axioms HardCore.mixedLaw

end Renewal
