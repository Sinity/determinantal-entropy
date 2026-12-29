import MixedLaw
import Exclusion
import Boundaries

/-! Composition check for the process, scanner, certificate and thinning modules.
This is a pointwise inequality. It does not assert attainment of the supremum. -/

namespace Renewal

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → Bool} {μ : MeasureTheory.Measure Ω}

/-- At the indicated marginal the process would realize an excluded mixed law. -/
theorem HardCore.exclude_density34 (h : HardCore X μ) (hd : density X μ = 305026 / 843779) :
    False :=
  Finite28.excludeLaw34 Finite28.realEmbed h.mixedLaw ((mixed_target X μ).mpr hd)

/-- Thinning of the mixed law excludes higher marginals as well. -/
theorem HardCore.density_lt_305026_843779 (h : HardCore X μ) : density X μ < 305026 / 843779 := by
  rw [← mixed_density X μ, ← Finite28.realEmbed_p]
  exact h.mixedLaw.lt_of_exclusion (by rw [Finite28.realEmbed_p]; norm_num)
    (fun _ => Finite28.excludeLaw34 Finite28.realEmbed)

#print axioms HardCore.exclude_density34
#print axioms HardCore.density_lt_305026_843779

end Renewal
