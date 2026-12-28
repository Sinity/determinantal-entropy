-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Past.Symbol
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The geometric mean of a symbol, with exp(-∞) = 0. -/
noncomputable section
namespace Past
open MeasureTheory Filter Topology
open AddCircle (haarAddCircle)

lemma GM_nonneg (g : UnitAddCircle → ℝ) : 0 ≤ GM g := by
  unfold GM; split_ifs <;> positivity

lemma GM_pos (g : UnitAddCircle → ℝ) : 0 < GM g ↔
    (∀ᵐ t ∂haarAddCircle, 0 < g t) ∧ Integrable (fun t => Real.log (g t)) haarAddCircle := by
  unfold GM
  split_ifs with h
  · simp [h, Real.exp_pos]
  · simp [h]

namespace Symbol
variable (s : Symbol)

/-- The logarithm cut off at height d. -/
def cut (d : ℝ) (t : UnitAddCircle) : ℝ := Real.log (max (s.f t) d)

lemma cut_meas (d : ℝ) : Measurable (s.cut d) :=
  Real.measurable_log.comp (s.meas.max measurable_const)

lemma cut_le {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1) (t : UnitAddCircle) : s.cut d t ≤ 0 :=
  Real.log_nonpos (h0.le.trans (le_max_right _ _)) (max_le (s.le_one t) h1)

lemma le_cut {d : ℝ} (h0 : 0 < d) (t : UnitAddCircle) : Real.log d ≤ s.cut d t :=
  Real.log_le_log h0 (le_max_right _ _)

lemma cut_int {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1) :
    Integrable (s.cut d) (haarAddCircle (T := 1)) := by
  refine Integrable.of_bound (s.cut_meas d).aestronglyMeasurable (-Real.log d)
    (.of_forall fun t => ?_)
  rw [Real.norm_of_nonpos (s.cut_le h0 h1 t)]
  exact neg_le_neg (s.le_cut h0 t)

/-- The heights 1/(n+1). -/
def step (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

lemma step_le (n : ℕ) : step n ≤ 1 := by
  unfold step
  rw [div_le_one (by positivity)]
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

lemma step_lim : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The definition of the geometric mean agrees with the limit of exp ∫ log max(f,d) as d → 0. -/
theorem tendsto_GM :
    Tendsto (fun n => Real.exp (∫ t, s.cut (step n) t ∂haarAddCircle)) atTop (𝓝 (GM s.f)) := by
  by_cases h : (∀ᵐ t ∂haarAddCircle, 0 < s.f t) ∧
      Integrable (fun t => Real.log (s.f t)) haarAddCircle
  · rw [GM, ite_eq_left h]
    refine (Real.continuous_exp.tendsto _).comp ?_
    refine tendsto_integral_of_dominated_convergence (fun t => |Real.log (s.f t)|)
      (fun n => (s.cut_meas _).aestronglyMeasurable) h.2.abs (fun n => ?_) ?_
    · filter_upwards [h.1] with t ht
      rw [Real.norm_of_nonpos (s.cut_le (step_pos n) (step_le n) t),
        abs_of_nonpos (Real.log_nonpos ht.le (s.le_one t))]
      exact neg_le_neg (Real.log_le_log ht (le_max_left _ _))
    · filter_upwards [h.1] with t ht
      refine ((Real.continuousAt_log ht.ne').tendsto).comp ?_
      have := (tendsto_const_nhds (x := s.f t)).max step_lim
      rwa [max_eq_left ht.le] at this
  · rw [GM, ite_eq_right h]
    refine Real.tendsto_exp_atBot.comp ?_
    let φ (n : ℕ) (t : UnitAddCircle) : ℝ := -s.cut (step n) t
    have φ0 (n t) : 0 ≤ φ n t := neg_nonneg.mpr (s.cut_le (step_pos n) (step_le n) t)
    have φm (n) : Measurable (φ n) := (s.cut_meas _).neg
    have mono : Monotone φ := by
      refine monotone_nat_of_le_succ fun n t => neg_le_neg (Real.log_le_log
        ((step_pos _).trans_le (le_max_right _ _)) (max_le_max le_rfl ?_))
      unfold step
      push_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have int (n) : Integrable (φ n) (haarAddCircle (T := 1)) :=
      (s.cut_int (step_pos n) (step_le n)).neg
    suffices Tendsto (fun n => ∫ t, φ n t ∂haarAddCircle) atTop atTop by
      refine (tendsto_neg_atTop_atBot.comp this).congr fun n => ?_
      simp only [Function.comp_apply, φ, integral_neg, neg_neg]
    refine tendsto_atTop_atTop_of_monotone' (fun m n q => integral_mono (int m) (int n) (mono q)) ?_
    rintro ⟨C, hC⟩
    have bound (n) : ∫⁻ t, ENNReal.ofReal (φ n t) ∂haarAddCircle ≤ ENNReal.ofReal C := by
      rw [← ofReal_integral_eq_lintegral_ofReal (int n) (.of_forall (φ0 n))]
      exact ENNReal.ofReal_le_ofReal (hC ⟨n, rfl⟩)
    have fin : ∫⁻ t, ⨆ n, ENNReal.ofReal (φ n t) ∂haarAddCircle < ⊤ := by
      rw [lintegral_iSup (fun n => (φm n).ennreal_ofReal)
        fun m n q t => ENNReal.ofReal_le_ofReal (mono q t)]
      exact (iSup_le bound).trans_lt ENNReal.ofReal_lt_top
    have ae := ae_lt_top (Measurable.iSup fun n => (φm n).ennreal_ofReal) fin.ne
    have pos : ∀ᵐ t ∂(haarAddCircle (T := 1)), 0 < s.f t := by
      filter_upwards [ae] with t ht
      refine (s.nonneg t).lt_of_ne' fun q => ht.ne ?_
      refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (Real.exp r)
      refine le_trans ?_ (le_iSup _ n)
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have : φ n t = Real.log (n + 1) := by
        simp only [φ, cut]
        rw [q, max_eq_right (step_pos n).le, step, one_div, Real.log_inv, neg_neg]
      rw [this, Real.le_log_iff_exp_le (by positivity)]
      linarith
    refine h ⟨pos, (Real.measurable_log.comp s.meas).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) fin
    filter_upwards [pos] with t ht
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
    refine le_trans ?_ (le_iSup _ n)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonpos (Real.log_nonpos ht.le (s.le_one t))]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [φ, cut, step, max_eq_left hn.le, le_refl]

end Symbol
end Past
