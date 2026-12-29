-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction.Necessity

/-! The integrability condition holds if and only if both f and 1 - f have an admissible polynomial.
    This gives the necessity in the theorem. -/
noncomputable section
namespace Prediction
open MeasureTheory Filter Topology
open scoped ENNReal

variable {d : ℕ} {s : Symbol d}

lemma Plus.pos (h : Plus s) : ∀ᵐ t, 0 < s.f t := by
  obtain ⟨c, hc, fin⟩ := h
  have m : AEMeasurable (fun t => ENNReal.ofReal (‖trig c t‖ ^ 2) / ENNReal.ofReal (s.f t)) volume :=
    (((trig_cont c).norm.pow 2).measurable.ennreal_ofReal.div s.meas.ennreal_ofReal).aemeasurable
  filter_upwards [ae_lt_top' m fin.ne, trig_ne hc] with t a b
  refine (s.nonneg t).lt_of_ne' fun q => ?_
  have p : 0 < ‖trig c t‖ ^ 2 := by have := norm_pos_iff.mpr b; positivity
  rw [q, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr p).ne'] at a
  exact lt_irrefl _ a

/-- Under the integrability condition 0 < f < 1 almost everywhere. -/
lemma Plus.range (h : Plus s) (h' : Plus s.dual) : ∀ᵐ t, 0 < s.f t ∧ s.f t < 1 := by
  filter_upwards [h.pos, h'.pos] with t a b
  exact ⟨a, sub_pos.mp b⟩

lemma Integrability.plus (h : Integrability s) : Plus s := by
  obtain ⟨c, hc, fin⟩ := h
  refine ⟨c, hc, (lintegral_mono fun t => ?_).trans_lt fin⟩
  exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right (s.nonneg t) (sub_le_self _ (s.nonneg t)))) _

lemma Integrability.dual (h : Integrability s) : Integrability s.dual := by
  obtain ⟨c, hc, fin⟩ := h
  refine ⟨c, hc, ?_⟩
  have e (t : Torus d) : s.dual.f t * (1 - s.dual.f t) = s.f t * (1 - s.f t) := by
    rw [Symbol.dual_f]; ring
  simpa only [e] using fin

/-- The product of the two admissible polynomials satisfies the integrability condition. -/
theorem integrability_iff : Integrability s ↔ Plus s ∧ Plus s.dual := by
  refine ⟨fun h => ⟨h.plus, h.dual.plus⟩, fun ⟨h, h'⟩ => ?_⟩
  have r := h.range h'
  obtain ⟨c, hc, fc⟩ := h
  obtain ⟨e, he, fe⟩ := h'
  refine ⟨conv c e, fun q => ?_, ?_⟩
  · have : ∀ᵐ _ : Torus d, False := by
      filter_upwards [trig_ne hc, trig_ne he] with t a b
      have := trig_conv c e t
      rw [q, trig_zero] at this
      exact mul_ne_zero a b this.symm
    exact this.exists.choose_spec
  · let A := ENNReal.ofReal (‖poly e‖ ^ 2)
    let B := ENNReal.ofReal (‖poly c‖ ^ 2)
    have mc : Measurable fun t => ENNReal.ofReal (‖trig c t‖ ^ 2) / ENNReal.ofReal (s.f t) :=
      ((trig_cont c).norm.pow 2).measurable.ennreal_ofReal.div s.meas.ennreal_ofReal
    have me : Measurable fun t => ENNReal.ofReal (‖trig e t‖ ^ 2) / ENNReal.ofReal (s.dual.f t) :=
      ((trig_cont e).norm.pow 2).measurable.ennreal_ofReal.div s.dual.meas.ennreal_ofReal
    calc
      _ ≤ ∫⁻ t, (A * (ENNReal.ofReal (‖trig c t‖ ^ 2) / ENNReal.ofReal (s.f t)) +
          B * (ENNReal.ofReal (‖trig e t‖ ^ 2) / ENNReal.ofReal (s.dual.f t))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [r] with t ⟨p, q⟩
        have q : 0 < 1 - s.f t := sub_pos.mpr q
        have bc : ‖trig c t‖ ^ 2 ≤ ‖poly c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (trig_bound c t) 2
        have be : ‖trig e t‖ ^ 2 ≤ ‖poly e‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (trig_bound e t) 2
        rw [Symbol.dual_f, ← ENNReal.ofReal_div_of_pos (mul_pos p q), ← ENNReal.ofReal_div_of_pos p,
          ← ENNReal.ofReal_div_of_pos q, ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [trig_conv, norm_mul, mul_pow]
        have id : ‖trig c t‖ ^ 2 * ‖trig e t‖ ^ 2 / (s.f t * (1 - s.f t)) =
            ‖trig e t‖ ^ 2 * (‖trig c t‖ ^ 2 / s.f t) + ‖trig c t‖ ^ 2 * (‖trig e t‖ ^ 2 / (1 - s.f t)) := by
          field_simp; ring
        rw [id]
        gcongr
      _ < ∞ := by
        rw [lintegral_add_left (mc.const_mul A), lintegral_const_mul A mc, lintegral_const_mul B me]
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top fc,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top fe⟩

lemma swap_cont {V : Type} : Continuous (swap : (V → Bool) → V → Bool) :=
  continuous_pi fun i => continuous_of_discreteTopology.comp (continuous_apply i)

lemma Symbol.strict_swap {μ : Measure (Site d → Bool)} (h : IsDPP μ s.kernel)
    (h0 : ¬ s.f =ᵐ[volume] 0) (h1 : ¬ s.f =ᵐ[volume] 1) : Strict (μ.map swap) s.dual.kernel :=
  s.dual.strict (s.swap_dpp h) (s.dual_ne h1) (s.dual_ne' h0)

/-- **Necessity.** If some version of the prediction is continuous at almost every observation, then
    |h|²/(f(1-f)) is integrable for some nonzero trigonometric polynomial h. -/
theorem necessity (h0 : ¬ s.f =ᵐ[volume] 0) (h1 : ¬ s.f =ᵐ[volume] 1)
    {μ : Measure (Site d → Bool)} (hμ : IsDPP μ s.kernel)
    (h : ∃ G, IsVersion μ G ∧ ∀ᵐ y ∂(μ.map others), ContinuousAt G y) : Integrability s := by
  have := hμ.prob
  obtain ⟨G, hG, hc⟩ := h
  have av := averages_of_version hG.ae_eq
  refine integrability_iff.mpr ⟨Symbol.plus_of_continuous (s.strict hμ h0 h1) av hc,
    Symbol.plus_of_continuous (Symbol.strict_swap hμ h0 h1) (averages_swap av) ?_⟩
  have e : (μ.map swap).map others = (μ.map (others (d := d))).map swap := by
    rw [Measure.map_map others_meas meas_swap, Measure.map_map meas_swap others_meas]
    rfl
  rw [e]
  refine (ae_map_iff meas_swap.aemeasurable (measurableSet_of_continuousAt _)).mpr ?_
  filter_upwards [hc] with y hy
  refine continuousAt_const.sub (ContinuousAt.comp (g := G) ?_ swap_cont.continuousAt)
  rwa [swap_swap]

end Prediction
