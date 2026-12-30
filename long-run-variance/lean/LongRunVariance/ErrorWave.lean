import LongRunVariance.PeriodicTower
import LongRunVariance.ErrorPeriod

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma uniform_wave {f : ℝ → ℂ} {B : ℝ} (b : 0 ≤ B)
    (c : ContDiff ℝ 42 f) (p : Function.Periodic f (2*π))
    (h : ∀ i ≤ 42, ∀ x : ℝ, ‖iteratedDeriv i f x‖ ≤ B) :
    ∃ E : Wave, WaveJet 42 ((4*π)^42*B) E ∧ ∀ t, E (angle t) = f t := by
  obtain ⟨u,g⟩ := tower_wave c p
  have a (i : ℕ) (hi : i ≤ 42) : ‖u i‖ ≤ (4*π)^42*B := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    induction x using QuotientAddGroup.induction_on with
    | _ y =>
      change ‖liftWave (u i) y‖ ≤ _
      rw [g i hi,towerLine,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 4*π)]
      exact mul_le_mul (pow_le_pow_right₀ (by linarith [two_le_pi]) hi)
        (h i hi _) (norm_nonneg _) (by positivity)
  refine ⟨u 0,⟨u,rfl,?_,a _ (by decide),a _ le_rfl⟩,?_⟩
  · intro i hi x
    rw [g i hi.le,g (i+1) hi]
    exact tower_deriv c hi x
  · intro t
    change liftWave (u 0) (t/(4*π)) = _
    rw [g 0 (by decide),towerLine,pow_zero,one_mul,iteratedDeriv_zero,
      mul_div_cancel₀ _ (by positivity : 4*π ≠ 0)]

theorem error_wave : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ), 0 < (n:ℝ) →
    ∀ R : ℝ, 1 ≤ R → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 2) →
    ∃ E : Wave, WaveJet 42 (K/R) E ∧ ∀ t, E (angle t) = smoothError R z t := by
  obtain ⟨C,c,g⟩ := error_uniform
  refine ⟨(4*π)^42*C,by positivity,?_⟩
  intro n hn R hr z hz
  obtain ⟨a,b⟩ := g n hn R hr z hz
  rw [mul_div_assoc]
  exact uniform_wave (div_nonneg c (zero_le_one.trans hr)) a (error_period R z) b

#print axioms error_wave
end
end LongRunVariance.Symbol.Propagation
