-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Past.Version

/-! If both geometric means are positive, the limit of the lower predictions is a version of the
    conditional probability that is continuous at almost every past. -/
noncomputable section
namespace Past
open MeasureTheory Filter Topology Finset

variable {s : Symbol} {μ : Measure (ℤ → Bool)}

/-- The limit of the lower predictions, as a function of the past. -/
def limit (μ : Measure (ℤ → Bool)) (y : Set.Iio (0:ℤ) → Bool) : ℝ :=
  ⨆ n, lower μ (recent n) (fut y)

section process
variable (h : Strict μ s.kernel)
include h

lemma lower_le_upper (m n : ℕ) (ω : ℤ → Bool) : lower μ (recent m) ω ≤ upper μ (recent n) ω :=
  ((lower_mono h ω (le_max_left m n)).trans (lower_le_pred h _ ω)).trans
    ((pred_le_upper h _ ω).trans (upper_anti h ω (le_max_right m n)))

lemma lower_bdd (ω : ℤ → Bool) : BddAbove (Set.range fun n => lower μ (recent n) ω) :=
  ⟨upper μ (recent 0) ω, by rintro _ ⟨n, rfl⟩; exact lower_le_upper h n 0 ω⟩

lemma lower_past (n : ℕ) (ω : ℤ → Bool) :
    lower μ (recent n) (fut (past ω)) = lower μ (recent n) ω :=
  lower_congr h fun i hi => fut_past ω (recent_neg i hi)

lemma upper_past (n : ℕ) (ω : ℤ → Bool) :
    upper μ (recent n) (fut (past ω)) = upper μ (recent n) ω :=
  upper_congr h fun i hi => fut_past ω (recent_neg i hi)

lemma lower_le_limit (n : ℕ) (y : Set.Iio (0:ℤ) → Bool) :
    lower μ (recent n) (fut y) ≤ limit μ y := le_ciSup (lower_bdd h (fut y)) n

lemma limit_le_upper (n : ℕ) (y : Set.Iio (0:ℤ) → Bool) :
    limit μ y ≤ upper μ (recent n) (fut y) := ciSup_le fun m => lower_le_upper h m n (fut y)

lemma limit_meas : Measurable (limit μ) :=
  Measurable.iSup fun n => (lower_meas h n).comp fut_meas

/-- The limit is continuous wherever the two extreme predictions merge. -/
theorem limit_continuousAt {y : Set.Iio (0:ℤ) → Bool}
    (hy : Tendsto (fun n => upper μ (recent n) (fut y) - lower μ (recent n) (fut y)) atTop (𝓝 0)) :
    ContinuousAt (limit μ) y := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := (hy.eventually_lt_const hε).exists
  have ev : ∀ᶠ z in 𝓝 y, ∀ i : Set.Iio (0:ℤ), i.1 ∈ recent n → z i = y i := by
    have fin : {i : Set.Iio (0:ℤ) | i.1 ∈ recent n}.Finite :=
      (recent n).finite_toSet.preimage Subtype.val_injective.injOn
    refine (eventually_all_finite fin).mpr fun i _ => ?_
    exact ((continuous_apply i).tendsto y) ((isOpen_discrete {y i}).mem_nhds rfl)
  filter_upwards [ev] with z hz
  have c : ∀ i ∈ recent n, fut z i = fut y i := fun i hi => by
    have q := recent_neg i hi
    simp only [fut, q, dite_true]
    exact hz ⟨i, q⟩ hi
  have a := lower_le_limit h n z
  have b := limit_le_upper h n z
  rw [lower_congr h c] at a
  rw [upper_congr h c] at b
  have a' := lower_le_limit h n y
  have b' := limit_le_upper h n y
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma lower_limit (ω : ℤ → Bool) :
    Tendsto (fun n => lower μ (recent n) ω) atTop (𝓝 (limit μ (past ω))) := by
  have := tendsto_atTop_ciSup (lower_mono h ω) (lower_bdd h ω)
  simpa only [limit, lower_past h] using this

lemma limit_nonneg (y : Set.Iio (0:ℤ) → Bool) : 0 ≤ limit μ y :=
  (lower_nonneg h 0 _).trans (lower_le_limit h 0 y)

lemma limit_le_one (y : Set.Iio (0:ℤ) → Bool) : limit μ y ≤ 1 :=
  (limit_le_upper h 0 y).trans (upper_le_one h 0 _)

variable (ha : 0 < GM s.f) (hb : 0 < GM s.dual.f)
include ha hb

/-- The extreme predictions merge almost surely. -/
theorem merge : ∀ᵐ ω ∂μ,
    Tendsto (fun n => upper μ (recent n) ω - lower μ (recent n) ω) atTop (𝓝 0) := by
  refine tendsto_of_integral_tendsto_of_antitone (F := fun _ => 0)
    (fun n => (upper_int h n).sub (lower_int h n)) (integrable_zero _ _ _) ?_ ?_ ?_
  · rw [integral_zero]; exact spread_lim h ha hb
  · refine .of_forall fun ω m n q => ?_
    have a := upper_anti h ω q
    have b := lower_mono h ω q
    dsimp only at a b ⊢
    linarith
  · exact .of_forall fun ω n => sub_nonneg.mpr (lower_le_upper h n n ω)

lemma upper_limit : ∀ᵐ ω ∂μ,
    Tendsto (fun n => upper μ (recent n) ω) atTop (𝓝 (limit μ (past ω))) := by
  filter_upwards [merge h ha hb] with ω a
  simpa using a.add (lower_limit h ω)

lemma pred_limit : ∀ᵐ ω ∂μ, Tendsto (fun n => pred μ n ω) atTop (𝓝 (limit μ (past ω))) := by
  filter_upwards [upper_limit h ha hb] with ω a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (lower_limit h ω) a (fun n => lower_le_pred h n ω)
    fun n => pred_le_upper h n ω

/-- The limit is continuous at almost every past. -/
theorem limit_continuous : ∀ᵐ y ∂(μ.map past), ContinuousAt (limit μ) y := by
  refine (ae_map_iff past_meas.aemeasurable (measurableSet_of_continuousAt _)).mpr ?_
  filter_upwards [merge h ha hb] with ω a
  refine limit_continuousAt h (a.congr fun n => ?_)
  rw [upper_past h, lower_past h]

/-- The limit is a version of the conditional probability given the whole past. -/
theorem limit_version : IsVersion μ (limit μ) := by
  obtain ⟨G, hG⟩ := exists_version h
  refine ⟨limit_meas h, .trans ?_ hG.ae_eq⟩
  filter_upwards [levy h hG.ae_eq, pred_limit h ha hb] with ω a b
  exact tendsto_nhds_unique b a

end process
end Past
