import DirectLift
import WindowLaw
import Supremum34
import Mathlib.Tactic.NormNum.OfScientific

/-! # The two-sided density problem at range two -/

open MeasureTheory HardCoreTransfer

namespace HardCoreTransfer.DirectLift

/-- One law on the two-sided sequence space realizes the explicit model,
including all its finite window probabilities at every integer offset. -/
theorem realization :
    ∃ μ : Measure (ℤ → Bool), Renewal.HardCore (fun i x => x i) μ ∧
      Renewal.density (fun i x => x i) μ = 361275780001 / 10^12 ∧
      ∀ l w, μ.real (maskEvent l w) = model.W w := by
  obtain ⟨μ, h, hd, hw⟩ := windowLaw.1.exists_realization
  exact ⟨μ, h, hd.trans windowLaw.2, hw⟩

end HardCoreTransfer.DirectLift

namespace Renewal

/-- Theorem 1 at range two. All probability spaces in Type are allowed.
No renewal hypothesis or maximizing process is needed. -/
theorem range_two :
    0.36127578 < sSup hardCoreDensities.{0} ∧
    sSup hardCoreDensities.{0} ≤ 305026 / 843779 ∧
    (305026 : ℝ) / 843779 < 0.3615 := by
  obtain ⟨μ, h, hd⟩ := DirectLift.windowLaw.1.exists_hardCore
  have mem : (361275780001 : ℝ) / 10^12 ∈ hardCoreDensities.{0} :=
    ⟨ℤ → Bool, inferInstance, fun i x => x i, μ, h, hd.trans DirectLift.windowLaw.2⟩
  exact ⟨lt_of_lt_of_le (by norm_num) (isLUB_densities.{0}.1 mem), sSup_densities_le,
    by norm_num⟩

end Renewal
