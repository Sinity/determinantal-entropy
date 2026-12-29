import Bounds

/-! Check the exact endpoints and the joint imports. -/

open MeasureTheory HardCoreTransfer Renewal

example :
    ∃ μ : Measure (ℤ → Bool), HardCore (fun i x => x i) μ ∧
      μ.real {x | x 0 = true} = 0.361275780001 ∧
      ∀ l w, μ.real (maskEvent l w) = DirectLift.model.W w := by
  obtain ⟨μ, hc, d, masks⟩ := DirectLift.realization
  exact ⟨μ, hc, d.trans (by norm_num), masks⟩

example : (0.36127578 : ℝ) < 361275780001 / 10^12 ∧
    361275780001 / 10^12 ≤ sSup hardCoreDensities.{0} ∧
    sSup hardCoreDensities.{0} < 0.3615 := by
  obtain ⟨μ, hc, d, _⟩ := DirectLift.realization
  exact ⟨by norm_num, isLUB_densities.{0}.1 ⟨ℤ → Bool, inferInstance, fun i x => x i, μ, hc, d⟩,
    lt_of_le_of_lt range_two.2.1 range_two.2.2⟩

#check HardCoreTransfer.DirectLift.realization
#check Renewal.range_two
#print axioms HardCoreTransfer.DirectLift.windowLaw
#print axioms HardCoreTransfer.WindowLaw.exists_realization
#print axioms HardCoreTransfer.WindowLaw.exists_hardCore
#print axioms HardCoreTransfer.DirectLift.realization
#print axioms Renewal.HardCore.density_lt_305026_843779
#print axioms Renewal.isLUB_densities
#print axioms Renewal.sSup_densities_le
#print axioms Renewal.range_two
