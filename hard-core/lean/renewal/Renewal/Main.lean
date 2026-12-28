import Renewal.Runs
import Renewal.Extension

/-! # The densest two-dependent hard-core renewal process -/

open MeasureTheory ProbabilityTheory

universe u

namespace Renewal

variable {α : ℝ}

/-- All first-return coefficients are nonnegative at the optimum. -/
lemma Root.feasible (r : Root α) : Feasible α (P α) where
  pos := by linarith [(bounds r).1]
  nonneg n := by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp [gap]
    · have := support r n hn
      split at this
      · exact this.ge
      · exact this.le

/-- The first twelve decimals of the maximal density. -/
lemma Root.digits (r : Root α) : 0.355293425804 ≤ P α ∧ P α < 0.355293425805 := by
  have hc : Continuous Q := by unfold Q; fun_prop
  have lo : 0 < Q (454329455781/1000000000000) := by norm_num [Q]
  have hi : Q (454329455782/1000000000000) < 0 := by norm_num [Q]
  obtain ⟨b, ⟨l, u⟩, h⟩ := intermediate_value_Icc' (by norm_num :
      ((454329455781/1000000000000) : ℝ) ≤ 454329455782/1000000000000) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (Q (454329455782/1000000000000)) (Q (454329455781/1000000000000)) from
      ⟨hi.le, lo.le⟩)
  have e : b = α := unique_root r ⟨by linarith, by linarith, h⟩
  subst e
  unfold P
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 3 * (b + 454329455781/1000000000000) - 2 by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ 3 * (b + 454329455782/1000000000000) - 2 by linarith)]

lemma mom_of_ones {ν : Measure (ℤ → Bool)} {m : Finset ℤ → ℝ} (h0 : ∀ S, 0 ≤ m S)
    (h : ∀ S, ν (ones S) = ENNReal.ofReal (m S)) (S : Finset ℤ) : mom coord ν S = m S := by
  have : ({x | ∀ i ∈ S, coord i x = true} : Set (ℤ → Bool)) = ones S := rfl
  rw [mom, this, Measure.real, h, ENNReal.toReal_ofReal (h0 S)]

/-- The extremal law. It is a renewal of density `P α` whose gaps have masses `gap α (P α) n`, and it is
the only law of density at least `P α` among stationary two-dependent hard-core processes in which one
of the runs `{0,2,4}` and `{0,2,4,6}` is no more likely than in a renewal. -/
theorem Root.optimum (r : Root α) :
    ∃ ν : Measure (ℤ → Bool), IsRenewal coord ν ∧ density coord ν = P α ∧
      (palm coord ν).map (spacing coord 0) = gapLaw α (P α) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (X : ℤ → Ω → Bool) (μ : Measure Ω), HardCore X μ → Short X μ →
        density X μ ≤ P α ∧ (density X μ = P α → μ.map (fun ω i => X i ω) = ν) := by
  have f := r.feasible
  obtain ⟨ν, hν, m⟩ := f.exists_law
  obtain ⟨ren, dens, law⟩ := f.isRenewal m
  refine ⟨ν, ren, dens, law, fun X μ h s => ⟨?_, fun e => ?_⟩⟩
  · rw [density_eq]; exact h.bound s r
  · rw [density_eq] at e
    have := law_unique h ren.toHardCore fun S => by
      rw [h.rigid s r e, mom_of_ones (moment_nonneg f.a_nonneg f.pos.le) m]
    rw [this]
    exact Measure.map_id

end Renewal
