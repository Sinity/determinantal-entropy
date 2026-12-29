import Density30.Defs
import Renewal.Necessity

/-! # Hard-core processes through their all-one probabilities

`Renewal.mom X μ S` is the probability of marks at every site of the finite set `S`. The three
conditions on these numbers are equivalent to the definition of the process. The proofs follow
`Renewal.Necessity` and `WindowLaw`, which treat range two. -/

open MeasureTheory ProbabilityTheory
open Renewal (mom ones translate mem_ones mem_translate measurableSet_ones ext_ones indepFun_ones
  ones_inter)

namespace Density30

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {X : ℤ → Ω → Bool} {μ : Measure Ω}

theorem mom_eq (S : Finset ℤ) : mom X μ S = μ.real ((fun ω i => X i ω) ⁻¹' ones S) := rfl

theorem measurable_family (h : ∀ i, Measurable (X i)) : Measurable fun ω i => X i ω :=
  Measurable.of_eval h

theorem mom_empty [IsProbabilityMeasure μ] : mom X μ ∅ = 1 := by simp [mom]

theorem mom_zero : mom X μ {0} = μ.real {ω | X 0 ω = true} := by simp [mom]

omit [MeasurableSpace Ω] in
theorem event_union (S T : Finset ℤ) : {ω | ∀ i ∈ S ∪ T, X i ω = true} =
    {ω | ∀ i ∈ S, X i ω = true} ∩ {ω | ∀ i ∈ T, X i ω = true} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Finset.mem_union, Set.mem_inter_iff]
  exact ⟨fun H => ⟨fun i hi => H i (.inl hi), fun i hi => H i (.inr hi)⟩,
    fun H i hi => hi.elim (H.1 i) (H.2 i)⟩

omit [MeasurableSpace Ω] in
theorem event_translate (t : ℤ) (S : Finset ℤ) : {ω | ∀ i ∈ translate t S, X i ω = true} =
    (fun ω i => X (i + t) ω) ⁻¹' ones S := by
  ext ω
  simp only [Set.mem_ofPred_eq, mem_translate, Set.mem_preimage, mem_ones]
  exact ⟨fun H i hi => H (i + t) (by simpa using hi), fun H i hi => by simpa using H (i - t) hi⟩

/-- The process from its all-one probabilities. -/
theorem HardCore.of_mom [IsProbabilityMeasure μ] (hX : ∀ i, Measurable (X i))
    (shift : ∀ (t : ℤ) (S : Finset ℤ), mom X μ (translate t S) = mom X μ S)
    (adjacent : ∀ i : ℤ, mom X μ {i, i + 1} = 0)
    (far : ∀ S T : Finset ℤ, (∀ s ∈ S, ∀ t ∈ T, (k : ℤ) < |s - t|) →
      mom X μ (S ∪ T) = mom X μ S * mom X μ T) : HardCore k X μ where
  probability := inferInstance
  measurable := hX
  stationary t := by
    have m : Measurable fun ω i => X (i + t) ω := Measurable.of_eval fun i => hX (i + t)
    have := (Measure.isProbabilityMeasure_map_iff (μ := μ) m.aemeasurable).mpr inferInstance
    refine ext_ones fun S => ?_
    rw [Measure.map_apply m (measurableSet_ones S),
      Measure.map_apply (measurable_family hX) (measurableSet_ones S), ← event_translate]
    exact (measureReal_eq_measureReal_iff).mp (shift t S)
  exclusion i := by
    have e : μ {ω | ∀ j ∈ ({i, i + 1} : Finset ℤ), X j ω = true} = 0 :=
      (measureReal_eq_zero_iff).mp (adjacent i)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp e] with ω hω H
    exact hω (by simpa using H)
  independent S T d := by
    refine indepFun_ones (Measurable.of_eval fun i => hX i.1) (Measurable.of_eval fun i => hX i.1)
      fun A B => ?_
    let A' := A.map (Function.Embedding.subtype (· ∈ S))
    let B' := B.map (Function.Embedding.subtype (· ∈ T))
    have ea : (fun ω (s : S) => X s ω) ⁻¹' ones A = {ω | ∀ i ∈ A', X i ω = true} := by
      ext ω; simp [ones, A']
    have eb : (fun ω (t : T) => X t ω) ⁻¹' ones B = {ω | ∀ i ∈ B', X i ω = true} := by
      ext ω; simp [ones, B']
    have sep : ∀ s ∈ A', ∀ t ∈ B', (k : ℤ) < |s - t| := by
      intro s hs t ht
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hs
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp ht
      exact d _ u.2 _ v.2
    have := far A' B' sep
    unfold mom at this
    rw [event_union] at this
    rw [ea, eb, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
    exact this

namespace HardCore

variable (h : HardCore k X μ)
include h

theorem mom_translate (t : ℤ) (S : Finset ℤ) : mom X μ (translate t S) = mom X μ S := by
  have m : Measurable fun ω i => X (i + t) ω := Measurable.of_eval fun i => h.measurable (i + t)
  have := congrArg (fun ν : Measure (ℤ → Bool) => ν (ones S)) (h.stationary t)
  simp only [Measure.map_apply m (measurableSet_ones S),
    Measure.map_apply (measurable_family h.measurable) (measurableSet_ones S)] at this
  unfold mom Measure.real
  rw [event_translate, this]
  rfl

theorem mom_union {S T : Finset ℤ} (d : ∀ s ∈ S, ∀ t ∈ T, (k : ℤ) < |s - t|) :
    mom X μ (S ∪ T) = mom X μ S * mom X μ T := by
  have full (U : Finset ℤ) : MeasurableSet {y : ↥(U : Set ℤ) → Bool | ∀ i, y i = true} := by
    have : {y : ↥(U : Set ℤ) → Bool | ∀ i, y i = true} = ones Finset.univ := by ext y; simp [ones]
    rw [this]
    exact measurableSet_ones _
  have e (U : Finset ℤ) : (fun ω (s : ↥(U : Set ℤ)) => X s ω) ⁻¹' {y | ∀ i, y i = true} =
      {ω | ∀ i ∈ U, X i ω = true} := by ext ω; simp
  have := (h.independent S T d).measure_inter_preimage_eq_mul _ _ (full S) (full T)
  rw [e, e] at this
  unfold mom Measure.real
  rw [event_union, this, ENNReal.toReal_mul]

theorem mom_adjacent {S : Finset ℤ} {i : ℤ} (h0 : i ∈ S) (h1 : i + 1 ∈ S) : mom X μ S = 0 := by
  unfold mom Measure.real
  rw [measure_eq_zero_iff_ae_notMem.mpr, ENNReal.toReal_zero]
  filter_upwards [h.exclusion i] with ω hω H
  exact hω ⟨H i h0, H (i + 1) h1⟩

end HardCore

/-- The conditions depend only on the all-one probabilities. -/
theorem HardCore.congr {Ω' : Type*} [MeasurableSpace Ω'] {Y : ℤ → Ω' → Bool} {ν : Measure Ω'}
    [IsProbabilityMeasure ν] (h : HardCore k X μ) (hY : ∀ i, Measurable (Y i))
    (e : ∀ S, mom Y ν S = mom X μ S) : HardCore k Y ν :=
  .of_mom hY (fun t S => by rw [e, e, h.mom_translate])
    (fun i => by rw [e]; exact h.mom_adjacent (i := i) (by simp) (by simp))
    (fun S T d => by rw [e, e, e, h.mom_union d])

/-- The law of the marks on the space of all configurations. -/
theorem HardCore.law (h : HardCore k X μ) :
    HardCore k (fun i (x : ℤ → Bool) => x i) (μ.map fun ω i => X i ω) ∧
      ∀ S, mom (fun i (x : ℤ → Bool) => x i) (μ.map fun ω i => X i ω) S = mom X μ S := by
  have := h.probability
  have m := measurable_family h.measurable
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) m.aemeasurable).mpr inferInstance
  have e (S) : mom (fun i (x : ℤ → Bool) => x i) (μ.map fun ω i => X i ω) S = mom X μ S := by
    unfold mom Measure.real
    exact congrArg ENNReal.toReal (Measure.map_apply m (measurableSet_ones S))
  exact ⟨h.congr measurable_pi_apply e, e⟩

end Density30
