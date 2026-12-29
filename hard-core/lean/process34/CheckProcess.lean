import Supremum34

open MeasureTheory ProbabilityTheory Renewal

#print Renewal.HardCore
#print Finite28.Law
#check Renewal.mixed_eq
#check Renewal.HardCore.mixedLaw
#check Renewal.HardCore.density_lt_305026_843779
#print axioms Finite28.exclude34
#print axioms Finite28.excludeLaw34
#print axioms Finite28.Law.lt_of_exclusion
#print axioms Renewal.HardCore.measurableSet_mixedEvent
#print axioms Renewal.HardCore.mixedLaw
#print axioms Renewal.HardCore.density_lt_305026_843779

example : maskSites 0 [] = ∅ := by decide
example : maskSites 0 [false, false] = ∅ := by decide
example : maskSites 0 [true, false, true] = {0, 2} := by decide
example : maskSites (-1) [false, true, true] = {0, 1} := by decide

variable {Ω : Type*} {X : ℤ → Ω → Bool}

-- The first coordinate is free, while the false bit in the suffix is compulsory.
example (ω : Ω) : ω ∈ mixedEvent X [false, true] [false, true] ↔
    X 1 ω = true ∧ X 2 ω = false ∧ X 3 ω = true := by
  norm_num [mixedEvent, maskSites, wordEvent]

variable [MeasurableSpace Ω] {μ : Measure Ω}

example (h : HardCore X μ) : mixed X μ [] [] = 1 := h.mixedLaw.norm
example (h : HardCore X μ) : mixed X μ [] [true] = density X μ :=
  (h.mixedLaw.one [] []).trans (mixed_density X μ)
example (h : HardCore X μ) : mixed X μ [true, true] [] = 0 := h.mixedLaw.adjacent [] []
example (h : HardCore X μ) :
    mixed X μ [true, false, false, true] [] = density X μ * density X μ := by
  rw [← mixed_density X μ]
  exact h.mixedLaw.gap [true] [true]

-- Density zero is allowed, and a process realizing it satisfies the same interface.
example (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Finite28.Law (mixed (fun _ _ => false) μ) ∧ density (fun _ _ => false) μ = 0 := by
  have h : HardCore (fun _ _ => false) μ := {
    probability := inferInstance
    measurable := fun _ => measurable_const
    stationary := fun _ => rfl
    exclusion := fun _ => by simp
    independent := fun S T _ =>
      indepFun_const_left (fun _ : S => false) (fun _ : Ω => fun _ : T => false) }
  exact ⟨h.mixedLaw, by simp [density]⟩

-- Compare directly with the unbundled marginal and the entire list of process hypotheses.
example (hp : IsProbabilityMeasure μ) (hm : ∀ i, Measurable (X i))
    (hs : ∀ k : ℤ, μ.map (fun ω i => X (i + k) ω) = μ.map (fun ω i => X i ω))
    (he : ∀ i, ∀ᵐ ω ∂μ, ¬ (X i ω = true ∧ X (i + 1) ω = true))
    (hi : ∀ S T : Set ℤ, (∀ s ∈ S, ∀ t ∈ T, 3 ≤ |s - t|) →
      IndepFun (fun ω (s : S) => X s ω) (fun ω (t : T) => X t ω) μ) :
    μ.real {ω | X 0 ω = true} < 305026 / 843779 :=
  (show HardCore X μ from ⟨hp, hm, hs, he, hi⟩).density_lt_305026_843779

#print Finite28.p
#check Finite28.margin34
#print axioms Finite28.margin34
#print hardCoreDensities
#check isLUB_densities
#check sSup_densities_le
#check sSup_densities_lt
#print axioms Renewal.sSup_densities_le
#print axioms Renewal.sSup_densities_lt

-- Expand the entire density set and check both comparisons at any universe.
universe u
example :
    let D := {d : ℝ | ∃ (Ω : Type u) (_m : MeasurableSpace Ω) (X : ℤ → Ω → Bool)
      (μ : Measure Ω), HardCore X μ ∧ μ.real {ω | X 0 ω = true} = d}
    D.Nonempty ∧ IsLUB D (sSup D) ∧ sSup D ≤ 305026 / 843779 ∧ sSup D < 723 / 2000 :=
  ⟨⟨0, zero_mem_hardCoreDensities.{u}⟩, isLUB_densities.{u}, sSup_densities_le.{u},
    sSup_densities_lt.{u}⟩
