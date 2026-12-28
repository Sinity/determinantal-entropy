import Renewal.Moments
import Renewal.Process
import Mathlib.Probability.Independence.InfinitePi

/-! # The one-sided renewal set with a given gap law -/

open MeasureTheory ProbabilityTheory

namespace Renewal

/-- The renewal set `{0, g 0, g 0 + g 1, …}`. -/
noncomputable def points (g : ℕ → ℕ) (n : ℕ) : Bool :=
  open Classical in decide (∃ m, ∑ j ∈ Finset.range m, g j = n)

lemma points_iff {g : ℕ → ℕ} {n : ℕ} :
    points g n = true ↔ ∃ m, ∑ j ∈ Finset.range m, g j = n := by simp [points]

lemma points_zero (g : ℕ → ℕ) : points g 0 = true := points_iff.mpr ⟨0, by simp⟩

/-- The gaps after the first one. -/
def tail (g : ℕ → ℕ) (j : ℕ) : ℕ := g (j + 1)

lemma points_step (g : ℕ → ℕ) {n : ℕ} (hn : n ≠ 0) :
    points g n = true ↔ g 0 ≤ n ∧ points (tail g) (n - g 0) = true := by
  simp only [points_iff]
  constructor
  · rintro ⟨m, hm⟩
    cases m with
    | zero => simp at hm; omega
    | succ m =>
      rw [Finset.sum_range_succ'] at hm
      exact ⟨by omega, m, by unfold tail; omega⟩
  · rintro ⟨h, m, hm⟩
    refine ⟨m + 1, ?_⟩
    rw [Finset.sum_range_succ']
    unfold tail at hm; omega

lemma measurable_points : Measurable points := by
  refine Measurable.of_eval fun n => measurable_to_bool ?_
  have : (fun g => points g n) ⁻¹' {true} =
      ⋃ m : ℕ, (fun g : ℕ → ℕ => ∑ j ∈ Finset.range m, g j) ⁻¹' {n} := by
    ext g; simp [points_iff]
  rw [this]
  exact MeasurableSet.iUnion fun m =>
    (Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply j) (measurableSet_singleton n)

lemma measurable_tail : Measurable tail := Measurable.of_eval fun j => measurable_pi_apply (j + 1)

variable (F : Measure ℕ) [IsProbabilityMeasure F]

/-- Independent gaps with law `F`. -/
noncomputable abbrev walk : Measure (ℕ → ℕ) := Measure.infinitePi fun _ => F

/-- The first gap is independent of the others, which again have law `walk F`. -/
lemma walk_step (A : Set ℕ) {B : Set (ℕ → ℕ)} (hB : MeasurableSet B) :
    walk F {g | g 0 ∈ A ∧ tail g ∈ B} = F A * walk F B := by
  have ind : iIndepFun (fun (i : ℕ) (g : ℕ → ℕ) => g i) (walk F) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => F) (X := fun _ x => x) fun _ => measurable_id
  have split : IndepFun (fun g : ℕ → ℕ => g 0) tail (walk F) := by
    have := indep_iSup_of_disjoint (fun i => (measurable_pi_apply (X := fun _ : ℕ => ℕ) i).comap_le)
      ind (S := {0}) (T := {0}ᶜ) (Set.disjoint_compl_right_iff_subset.mpr le_rfl)
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right this ?_) ?_
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun j => ?_
      rw [MeasurableSpace.comap_comp]
      exact le_iSup₂_of_le (j + 1) (by simp) le_rfl
    · exact le_iSup₂_of_le 0 (by simp) le_rfl
  have law0 : (walk F).map (fun g => g 0) = F := Measure.infinitePi_map_eval (fun _ : ℕ => F) 0
  have law1 : (walk F).map tail = walk F :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => F) (f := fun j : ℕ => j + 1)
      (add_left_injective 1)
  have := split.measure_inter_preimage_eq_mul A B (MeasurableSet.of_discrete) hB
  rw [← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
    ← Measure.map_apply measurable_tail hB, law0, law1] at this
  exact this

/-- Probability of a point at `n`. -/
noncomputable def hit (n : ℕ) : ENNReal := walk F {g | points g n = true}

/-- A point at `n` with prescribed behaviour from there on. -/
def from' (B : Set (ℕ → Bool)) (n : ℕ) : Set (ℕ → ℕ) :=
  {g | points g n = true ∧ (fun k => points g (n + k)) ∈ B}

lemma measurableSet_from {B : Set (ℕ → Bool)} (hB : MeasurableSet B) (n : ℕ) :
    MeasurableSet (from' B n) := by
  change MeasurableSet ({g | points g n = true} ∩ {g | (fun k => points g (n + k)) ∈ B})
  refine MeasurableSet.inter ?_ ?_
  · exact ((measurable_pi_apply n).comp measurable_points) (measurableSet_singleton true)
  · exact (Measurable.of_eval fun k => (measurable_pi_apply (n + k)).comp measurable_points) hB

/-- Decomposition over the first gap. -/
lemma from_step {B : Set (ℕ → Bool)} (hB : MeasurableSet B) {n : ℕ} (hn : n ≠ 0) :
    walk F (from' B n) = ∑ k ∈ Finset.range (n + 1), F {k} * walk F (from' B (n - k)) := by
  have e : from' B n = ⋃ k ∈ Finset.range (n + 1), {g | g 0 ∈ ({k} : Set ℕ) ∧ tail g ∈ from' B (n - k)} := by
    ext g
    simp only [from', Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_singleton_iff,
      exists_prop]
    rw [points_step g hn]
    have shift (h : g 0 ≤ n) : (fun k => points g (n + k)) = fun k => points (tail g) (n - g 0 + k) := by
      funext k
      rw [Bool.eq_iff_iff, points_step g (by omega), show n + k - g 0 = n - g 0 + k by omega]
      exact ⟨fun H => H.2, fun H => ⟨by omega, H⟩⟩
    constructor
    · rintro ⟨⟨h, h1⟩, h2⟩
      exact ⟨g 0, by omega, rfl, h1, shift h ▸ h2⟩
    · rintro ⟨k, h, rfl, h1, h2⟩
      exact ⟨⟨by omega, h1⟩, (shift (by omega)).symm ▸ h2⟩
  rw [e, measure_biUnion_finset]
  · exact Finset.sum_congr rfl fun k _ => walk_step F {k} (measurableSet_from hB _)
  · intro i _ j _ hij
    refine Set.disjoint_left.mpr fun g hi hj => hij ?_
    exact hi.1.symm.trans hj.1
  · intro k _
    exact ((measurable_pi_apply 0) (measurableSet_singleton k)).inter
      (measurable_tail (measurableSet_from hB _))

omit [IsProbabilityMeasure F] in
lemma hit_eq (n : ℕ) : hit F n = walk F (from' Set.univ n) := by simp [hit, from']

lemma hit_zero : hit F 0 = 1 := by simp [hit, points_zero]

/-- The renewal equation. -/
lemma hit_step {n : ℕ} (hn : n ≠ 0) :
    hit F n = ∑ k ∈ Finset.range (n + 1), F {k} * hit F (n - k) := by
  simp only [hit_eq]
  exact from_step F MeasurableSet.univ hn

/-- Regeneration: beyond a point at `n` the renewal set starts afresh. -/
theorem regeneration (h0 : F {0} = 0) {B : Set (ℕ → Bool)} (hB : MeasurableSet B) (n : ℕ) :
    walk F (from' B n) = hit F n * walk F {g | points g ∈ B} := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [hit_zero, one_mul]
      congr 1
      ext g
      simp [from', points_zero]
    · rw [from_step F hB hn, hit_step F hn, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [h0]
      · rw [ih (n - k) (by omega), mul_assoc]

/-! ## Recovering the gaps -/

/-- Positive gaps are the successive gaps of their renewal set. -/
lemma gaps_points {g : ℕ → ℕ} (h : ∀ j, g j ≠ 0) (k : ℕ) : gaps (points g) k = g k := by
  let s (m : ℕ) := ∑ j ∈ Finset.range m, g j
  have mono : StrictMono s := strictMono_nat_of_lt_succ fun m => by
    simp only [s, Finset.sum_range_succ]
    have := h m; omega
  have range : Set.range s = {n | points g n = true} := by
    ext n; simp [points_iff, s]
  have inf : {n | points g n = true}.Infinite := range ▸ Set.infinite_range_of_injective mono.injective
  have eq : s = Nat.nth fun n => points g n = true := by
    refine (StrictMono.range_inj_of_wellFoundedLT mono (Nat.nth_strictMono inf)).mp ?_
    rw [range, Nat.range_nth_of_infinite inf]
  rw [gaps, ← eq]
  simp [s, Finset.sum_range_succ]

lemma walk_positive (h0 : F {0} = 0) : ∀ᵐ g ∂walk F, ∀ j, g j ≠ 0 := by
  refine ae_all_iff.mpr fun j => ?_
  have : (walk F).map (fun g => g j) {0} = 0 := by
    rw [show (walk F).map (fun g => g j) = F from Measure.infinitePi_map_eval (fun _ : ℕ => F) j, h0]
  rw [Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton 0)] at this
  exact measure_eq_zero_iff_ae_notMem.mp this

/-- The gaps of the renewal set are independent with law `F`. -/
theorem map_gaps_points (h0 : F {0} = 0) :
    ((walk F).map points).map (fun y k => gaps y k) = walk F := by
  have mg : Measurable fun (y : ℕ → Bool) k => gaps y k := Measurable.of_eval measurable_gaps
  rw [Measure.map_map mg measurable_points]
  have : ((fun (y : ℕ → Bool) k => gaps y k) ∘ points) =ᵐ[walk F] id := by
    filter_upwards [walk_positive F h0] with g hg
    funext k
    exact gaps_points hg k
  rw [Measure.map_congr this, Measure.map_id]

end Renewal
