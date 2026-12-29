import Density30.Moments
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # The maximum is attained at every range

Laws on `ℤ → Bool` form a compact space. The all-one events are open and closed, so their
probabilities are continuous, and the conditions on the process are closed. -/

open MeasureTheory ProbabilityTheory Topology
open Renewal (mom ones translate measurableSet_ones)

namespace Density30

universe u

/-- The coordinates of a configuration. -/
abbrev coord (i : ℤ) (x : ℤ → Bool) : Bool := x i

theorem isClopen_ones (S : Finset ℤ) : IsClopen (ones S : Set (ℤ → Bool)) := by
  have : (ones S : Set (ℤ → Bool)) = ⋂ i ∈ S, (fun x : ℤ → Bool => x i) ⁻¹' {true} := by
    ext x; simp [ones]
  rw [this]
  exact isClopen_biInter_finset fun i _ => (isClopen_discrete _).preimage (continuous_apply i)

theorem continuous_mom (S : Finset ℤ) :
    Continuous fun P : ProbabilityMeasure (ℤ → Bool) => mom coord (P : Measure (ℤ → Bool)) S := by
  have c : Continuous fun P : ProbabilityMeasure (ℤ → Bool) => P (ones S) :=
    continuous_iff_continuousAt.mpr fun P =>
      ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto Filter.tendsto_id (isClopen_ones S)
  exact NNReal.continuous_coe.comp c

/-- The stationary `k`-dependent hard-core laws. -/
def laws (k : ℕ) : Set (ProbabilityMeasure (ℤ → Bool)) := {P | HardCore k coord (P : Measure (ℤ → Bool))}

theorem isClosed_laws (k : ℕ) : IsClosed (laws k) := by
  have e : laws k =
      (⋂ (t : ℤ) (S : Finset ℤ), {P : ProbabilityMeasure (ℤ → Bool) |
        mom coord (P : Measure (ℤ → Bool)) (translate t S) = mom coord (P : Measure (ℤ → Bool)) S}) ∩
      (⋂ i : ℤ, {P : ProbabilityMeasure (ℤ → Bool) |
        mom coord (P : Measure (ℤ → Bool)) {i, i + 1} = 0}) ∩
      (⋂ (S : Finset ℤ) (T : Finset ℤ) (_ : ∀ s ∈ S, ∀ t ∈ T, (k : ℤ) < |s - t|),
        {P : ProbabilityMeasure (ℤ → Bool) | mom coord (P : Measure (ℤ → Bool)) (S ∪ T) =
          mom coord (P : Measure (ℤ → Bool)) S * mom coord (P : Measure (ℤ → Bool)) T}) := by
    ext P
    simp only [laws, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.mom_translate, fun i => h.mom_adjacent (i := i) (by simp) (by simp)⟩,
        fun _ _ d => h.mom_union d⟩,
      fun h => .of_mom measurable_pi_apply h.1.1 h.1.2 h.2⟩
  rw [e]
  refine (IsClosed.inter ?_ ?_).inter ?_
  · exact isClosed_iInter fun t => isClosed_iInter fun S =>
      isClosed_eq (continuous_mom _) (continuous_mom _)
  · exact isClosed_iInter fun i => isClosed_eq (continuous_mom _) continuous_const
  · exact isClosed_iInter fun S => isClosed_iInter fun T => isClosed_iInter fun _ =>
      isClosed_eq (continuous_mom _) ((continuous_mom _).mul (continuous_mom _))

/-- No marks at all. -/
theorem hardCore_empty (k : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : HardCore k (fun _ _ => false) μ where
  probability := inferInstance
  measurable _ := measurable_const
  stationary _ := rfl
  exclusion _ := by simp
  independent S T _ := indepFun_const_left (fun _ : S => false) (fun _ : Ω => fun _ : T => false)

theorem laws_nonempty (k : ℕ) : (laws k).Nonempty := by
  have h := (hardCore_empty k (Measure.dirac ())).law.1
  exact ⟨⟨_, h.probability⟩, h⟩

/-- A law on configurations gives a process in any universe. -/
theorem mem_densities_of_law {k : ℕ} {P : Measure (ℤ → Bool)} (h : HardCore k coord P) :
    mom coord P {0} ∈ densities.{u} k := by
  have := h.probability
  let Y : ℤ → ULift.{u} (ℤ → Bool) → Bool := fun i x => x.down i
  have up : Measurable (ULift.up.{u} : (ℤ → Bool) → ULift.{u} (ℤ → Bool)) := measurable_up
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) up.aemeasurable).mpr inferInstance
  have hY (i : ℤ) : Measurable (Y i) := (measurable_pi_apply i).comp measurable_down
  have e (S) : mom Y (P.map ULift.up) S = mom coord P S := by
    unfold mom Measure.real
    exact congrArg ENNReal.toReal
      (Measure.map_apply up (measurable_family hY (measurableSet_ones S)))
  exact ⟨_, _, Y, _, h.congr hY e, by rw [← mom_zero, e]⟩

/-- Every density is the density of a law on configurations. -/
theorem mem_densities_iff {k : ℕ} {p : ℝ} :
    p ∈ densities.{u} k ↔ ∃ P ∈ laws k, mom coord (P : Measure (ℤ → Bool)) {0} = p := by
  constructor
  · rintro ⟨Ω, _, X, μ, h, rfl⟩
    exact ⟨⟨_, h.law.1.probability⟩, h.law.1, (h.law.2 _).trans mom_zero⟩
  · rintro ⟨P, h, rfl⟩
    exact mem_densities_of_law h

/-- The set of densities does not depend on the universe. -/
theorem densities_eq (k : ℕ) : densities.{u} k = densities.{0} k := by
  ext p; rw [mem_densities_iff, mem_densities_iff]

/-- The maximum exists at every range. -/
theorem isGreatest_M (k : ℕ) : IsGreatest (densities.{u} k) (M k) := by
  obtain ⟨P, hP, hm⟩ := (isClosed_laws k).isCompact.exists_isMaxOn (laws_nonempty k)
    (continuous_mom {0}).continuousOn
  have g : IsGreatest (densities.{0} k) (mom coord (P : Measure (ℤ → Bool)) {0}) := by
    refine ⟨mem_densities_of_law hP, ?_⟩
    intro p hp
    obtain ⟨Q, hQ, rfl⟩ := mem_densities_iff.mp hp
    exact hm hQ
  rw [densities_eq, M, g.csSup_eq]
  exact g

end Density30
