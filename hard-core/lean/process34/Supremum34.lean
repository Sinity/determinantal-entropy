import Process34

/-! A uniform upper bound for densities on arbitrary probability spaces.
Compactness and existence of a maximizer are unnecessary for this comparison. -/

open MeasureTheory ProbabilityTheory

namespace Renewal

universe u

/-- All attainable densities of stationary two-dependent hard-core processes.
The ambient space, its measurable structure and the probability measure may all vary. -/
def hardCoreDensities : Set ℝ :=
  {d | ∃ (Ω : Type u) (_m : MeasurableSpace Ω) (X : ℤ → Ω → Bool) (μ : Measure Ω),
    HardCore X μ ∧ density X μ = d}

theorem zero_mem_hardCoreDensities : 0 ∈ hardCoreDensities.{u} := by
  let m : MeasurableSpace PUnit.{u+1} := ⊤
  let μ : Measure PUnit.{u+1} := Measure.dirac PUnit.unit
  have hp : IsProbabilityMeasure μ := by unfold μ; infer_instance
  refine ⟨PUnit.{u+1}, m, fun _ _ => false, μ, ?_, by simp [density]⟩
  exact {
    probability := inferInstance
    measurable := fun _ => measurable_const
    stationary := fun _ => rfl
    exclusion := fun _ => by simp
    independent := fun S T _ =>
      indepFun_const_left (fun _ : S => false) (fun _ : PUnit.{u+1} => fun _ : T => false) }

/-- A single bound independent of the process or its probability space. -/
theorem densities_upperBound :
    (305026 : ℝ) / 843779 ∈ upperBounds hardCoreDensities.{u} := by
  rintro d ⟨Ω, m, X, μ, h, rfl⟩
  exact h.density_lt_305026_843779.le

theorem isLUB_densities : IsLUB hardCoreDensities.{u} (sSup hardCoreDensities.{u}) :=
  isLUB_csSup ⟨0, zero_mem_hardCoreDensities⟩ ⟨_, densities_upperBound⟩

theorem sSup_densities_le : sSup hardCoreDensities.{u} ≤ 305026 / 843779 :=
  isLUB_densities.2 densities_upperBound

/-- Exact separation of the two density thresholds. -/
theorem threshold_difference :
    (723 : ℝ) / 2000 - 305026 / 843779 = 217 / 1687558000 := by norm_num

/-- Strictness at the published threshold follows without taking a maximizing law. -/
theorem sSup_densities_lt : sSup hardCoreDensities.{u} < 723 / 2000 :=
  lt_of_le_of_lt sSup_densities_le (sub_pos.mp (by rw [threshold_difference]; norm_num))

/-- Recover the original pointwise statement from the supremum comparison. -/
theorem HardCore.density_lt_723_2000 {Ω : Type u} [m : MeasurableSpace Ω]
    {X : ℤ → Ω → Bool} {μ : Measure Ω} (h : HardCore X μ) :
    density X μ < 723 / 2000 :=
  lt_of_le_of_lt (isLUB_densities.{u}.1 (show density X μ ∈ hardCoreDensities.{u} from
    ⟨Ω, m, X, μ, h, rfl⟩)) sSup_densities_lt

#print axioms zero_mem_hardCoreDensities
#print axioms densities_upperBound
#print axioms isLUB_densities
#print axioms sSup_densities_le
#print axioms threshold_difference
#print axioms sSup_densities_lt
#print axioms HardCore.density_lt_723_2000

end Renewal
