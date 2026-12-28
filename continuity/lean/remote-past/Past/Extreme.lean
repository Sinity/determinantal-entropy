-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Past.Prediction

/-! The extreme continuations of a recent word and their monotone limits. -/
noncomputable section
namespace Past
open MeasureTheory Filter Topology Finset

/-- The prediction from the n most recent bits. -/
def pred (μ : Measure (ℤ → Bool)) (n : ℕ) (ω : ℤ → Bool) : ℝ := given μ (recent n) ω {0}

variable {μ : Measure (ℤ → Bool)} {K : ℤ → ℤ → ℂ}

lemma cond_real {A : Set (ℤ → Bool)} (hA : MeasurableSet A) (B : Set (ℤ → Bool)) :
    (ProbabilityTheory.cond μ A).real B = μ.real (A ∩ B) / μ.real A := by
  rw [Measure.real, ProbabilityTheory.cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
    inv_mul_eq_div]
  rfl

lemma forced_eq (h : Strict μ K) {S E : Finset ℤ} (hd : Disjoint S E) (ω : ℤ → Bool) :
    forced μ S E true ω = given μ (S ∪ E) (fill E ω) {0} := by
  have := h.dpp.prob
  have e : seen S E true ω = cyl (S ∪ E) (fill E ω) := by rw [cyl_fill hd]; rfl
  rw [forced, e, cond_real (meas_cyl _ _), given_single]

lemma swap_seen (S E : Finset ℤ) (z : Bool) (ω : ℤ → Bool) :
    swap ⁻¹' seen S E z ω = seen S E (!z) (swap ω) := by
  ext η
  simp only [seen, swap, Set.mem_preimage, Set.mem_ofPred_eq]
  refine and_congr (forall₂_congr fun i _ => ?_) (forall₂_congr fun i _ => ?_)
  · cases η i <;> cases ω i <;> simp
  · cases η i <;> cases z <;> simp

lemma meas_seen (S E : Finset ℤ) (z : Bool) (ω : ℤ → Bool) : MeasurableSet (seen S E z ω) :=
  (meas_cyl S ω).inter (meas_cyl E fun _ => z)

/-- Exchanging zeros and ones turns a prediction into the complementary one. -/
lemma forced_swap (h : Strict μ K) {S E : Finset ℤ} (hd : Disjoint S E) (ω : ℤ → Bool) :
    forced (μ.map swap) S E true (swap ω) = 1 - forced μ S E false ω := by
  have := h.dpp.prob
  have m : MeasurableSet {η : ℤ → Bool | η 0 = true} := meas_site 0 true
  have p : 0 < μ.real (seen S E false ω) := by
    have : seen S E false ω = cyl (S ∪ E) fun i => if i ∈ E then false else ω i := by
      rw [cyl_union]
      ext η
      refine and_congr (forall₂_congr fun i hi => ?_) (forall₂_congr fun i hi => ?_)
      · simp [Finset.disjoint_left.mp hd hi]
      · simp [hi]
    rw [this]; exact h.word_pos _ _
  rw [forced, forced, cond_real (meas_seen _ _ _ _), cond_real (meas_seen _ _ _ _),
    map_measureReal_apply meas_swap (meas_seen _ _ _ _),
    map_measureReal_apply meas_swap ((meas_seen _ _ _ _).inter m), Set.preimage_inter, swap_seen,
    swap_swap, Bool.not_true]
  have e : seen S E false ω ∩ swap ⁻¹' {η | η 0 = true} = seen S E false ω \ {η | η 0 = true} := by
    ext η; simp [swap]
  have := measureReal_inter_add_sdiff (μ := μ) (s := seen S E false ω) m
  rw [e]
  field_simp
  linarith

/-- The prediction from the n most recent bits followed by k ones. -/
def low (μ : Measure (ℤ → Bool)) (n k : ℕ) (ω : ℤ → Bool) : ℝ :=
  given μ (recent (n + k)) (tail n ω) {0}

lemma given_congr {F : Finset ℤ} {x y : ℤ → Bool} (h : ∀ i ∈ F, x i = y i) (E : Finset ℤ) :
    given μ F x E = given μ F y E := by
  unfold given; rw [cyl_congr h]

lemma mem_recent {n : ℕ} {i : ℤ} : i ∈ recent n ↔ -(n:ℤ) ≤ i ∧ i < 0 := mem_Ico

lemma low_zero (n : ℕ) (ω : ℤ → Bool) : low μ n 0 ω = pred μ n ω :=
  given_congr (fun _ hi => ite_eq_right (not_lt.mpr (mem_recent.mp hi).1)) _

/-- The sites between n + 1 and n + k before the origin. -/
def far (n k : ℕ) : Finset ℤ := Ico (-(n:ℤ) - k) (-n)

lemma recent_add (n k : ℕ) : recent (n + k) = recent n ∪ far n k := by
  ext i; simp only [recent, far, mem_Ico, mem_union]; push_cast; omega

lemma far_disj (n k : ℕ) : Disjoint (recent n) (far n k) := by
  refine Finset.disjoint_left.mpr fun i a b => ?_
  simp only [recent, far, mem_Ico] at a b; omega

lemma low_eq (n k : ℕ) (ω : ℤ → Bool) :
    low μ n k ω = given μ (recent n ∪ far n k) (fill (far n k) ω) {0} := by
  rw [low, recent_add]
  refine given_congr (fun i hi => ?_) _
  have : i < -(n:ℤ) ↔ i ∈ far n k := by
    simp only [recent, far, mem_Ico, mem_union] at hi ⊢; omega
  simp only [tail, fill, this]

lemma zero_disj {F : Finset ℤ} (h : ∀ i ∈ F, i < 0) : Disjoint F {0} := by
  simpa using fun q => (h 0 q).false

lemma recent_neg {n : ℕ} : ∀ i ∈ recent n, i < 0 := fun _ hi => (mem_recent.mp hi).2

lemma far_neg {n k : ℕ} : ∀ i ∈ far n k, i < 0 := fun i hi => by
  have := (mem_Ico.mp hi).2; omega

/-- Continuing by ones on more sites lowers the prediction. -/
lemma forced_mono (h : Strict μ K) {S E E' : Finset ℤ} (hS : ∀ i ∈ S, i < 0) (hE : ∀ i ∈ E', i < 0)
    (hd : Disjoint S E') (sub : E ⊆ E') (ω : ℤ → Bool) :
    forced μ S E' true ω ≤ forced μ S E true ω := by
  rw [forced_eq h hd, forced_eq h (hd.mono_right sub)]
  have := h.extend (F := S ∪ E) (E := {0}) (T := E' \ E)
    (zero_disj fun i hi => (mem_union.mp hi).elim (hS i) fun q => hE i (sub q)) (fill E ω)
    (disjoint_union_left.mpr ⟨hd.mono_right sdiff_subset, disjoint_sdiff⟩)
    (by simpa using fun q => absurd (hE 0 q) (lt_irrefl _))
  rw [union_assoc, union_sdiff_of_subset sub] at this
  refine le_trans (le_of_eq (given_congr (fun i _ => ?_) _)) this
  by_cases a : i ∈ E
  · simp [fill, a, sub a]
  · simp [fill, a]

lemma low_forced (h : Strict μ K) (n k : ℕ) (ω : ℤ → Bool) :
    low μ n k ω = forced μ (recent n) (far n k) true ω := by
  rw [low_eq, forced_eq h (far_disj n k)]

lemma forced_nonneg (S E : Finset ℤ) (z : Bool) (ω : ℤ → Bool) : 0 ≤ forced μ S E z ω :=
  measureReal_nonneg

lemma low_nonneg (n k : ℕ) (ω : ℤ → Bool) : 0 ≤ low μ n k ω := given_nonneg _ _ _

lemma low_bdd (n : ℕ) (ω : ℤ → Bool) : BddBelow (Set.range fun k => low μ n k ω) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact low_nonneg n k ω⟩

lemma low_anti (h : Strict μ K) (n : ℕ) (ω : ℤ → Bool) : Antitone fun k => low μ n k ω := by
  intro k l hkl
  simp only [low_forced h]
  exact forced_mono h recent_neg far_neg (far_disj n l)
    (Ico_subset_Ico_left (by have : (k:ℤ) ≤ l := by exact_mod_cast hkl
                             omega)) ω

/-- The infimum over all finite exteriors is the limit along intervals. -/
theorem lower_eq (h : Strict μ K) (n : ℕ) (ω : ℤ → Bool) :
    lower μ (recent n) ω = ⨅ k, low μ n k ω := by
  have : Nonempty {E : Finset ℤ // ∀ i ∈ E, i < 0 ∧ i ∉ recent n} := ⟨⟨∅, by simp⟩⟩
  have bdd : BddBelow (Set.range fun E : {E : Finset ℤ // ∀ i ∈ E, i < 0 ∧ i ∉ recent n} =>
      forced μ (recent n) E true ω) := ⟨0, by rintro _ ⟨E, rfl⟩; exact forced_nonneg _ _ _ _⟩
  refine le_antisymm (le_ciInf fun k => ?_) (le_ciInf fun E => ?_)
  · rw [low_forced h]
    exact ciInf_le bdd ⟨far n k, fun i hi => ⟨far_neg i hi,
      fun q => Finset.disjoint_left.mp (far_disj n k) q hi⟩⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, E.1 ⊆ far n k := by
      refine ⟨∑ i ∈ E.1, i.natAbs, fun i hi => ?_⟩
      have a : i.natAbs ≤ ∑ i ∈ E.1, i.natAbs :=
        single_le_sum (f := fun m : ℤ => m.natAbs) (fun _ _ => Nat.zero_le _) hi
      have b := E.2 i hi
      simp only [recent, far, mem_Ico] at b ⊢; omega
    refine (ciInf_le (low_bdd n ω) k).trans ?_
    rw [low_forced h]
    exact forced_mono h recent_neg far_neg (far_disj n k) hk ω

lemma low_lim (h : Strict μ K) (n : ℕ) (ω : ℤ → Bool) :
    Tendsto (fun k => low μ n k ω) atTop (𝓝 (lower μ (recent n) ω)) := by
  rw [lower_eq h]
  exact tendsto_atTop_ciInf (low_anti h n ω) (low_bdd n ω)

lemma lower_le (h : Strict μ K) (n k : ℕ) (ω : ℤ → Bool) :
    lower μ (recent n) ω ≤ low μ n k ω := by
  rw [lower_eq h]; exact ciInf_le (low_bdd n ω) k

lemma lower_le_pred (h : Strict μ K) (n : ℕ) (ω : ℤ → Bool) :
    lower μ (recent n) ω ≤ pred μ n ω := by
  rw [← low_zero]; exact lower_le h n 0 ω

lemma lower_nonneg (h : Strict μ K) (n : ℕ) (ω : ℤ → Bool) : 0 ≤ lower μ (recent n) ω := by
  rw [lower_eq h]; exact le_ciInf fun k => low_nonneg n k ω

lemma pred_le_one (h : Strict μ K) (n : ℕ) (ω : ℤ → Bool) : pred μ n ω ≤ 1 := h.given_le_one _ _ _

lemma pred_nonneg (n : ℕ) (ω : ℤ → Bool) : 0 ≤ pred μ n ω := given_nonneg _ _ _

/-- Longer words raise the infimum. -/
theorem lower_mono (h : Strict μ K) (ω : ℤ → Bool) : Monotone fun n => lower μ (recent n) ω := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [lower_eq h (n + 1)]
  refine le_ciInf fun k => (lower_le h n (1 + k) ω).trans ?_
  have := h.flip (F := recent (n + 1 + k)) (zero_disj recent_neg) (tail (n + 1) ω)
    (T := {-(n:ℤ) - 1}) (by simp [mem_recent]; omega)
  refine le_trans (le_of_eq ?_) this
  rw [low, ← add_assoc]
  refine given_congr (fun i _ => ?_) _
  simp only [tail, fill, mem_singleton]
  push_cast
  split_ifs <;> first | rfl | omega

lemma pred_congr {n : ℕ} {x y : ℤ → Bool} (h : ∀ i ∈ recent n, x i = y i) :
    pred μ n x = pred μ n y := given_congr h _

lemma lower_congr (h : Strict μ K) {n : ℕ} {x y : ℤ → Bool} (e : ∀ i ∈ recent n, x i = y i) :
    lower μ (recent n) x = lower μ (recent n) y := by
  rw [lower_eq h, lower_eq h]
  congr 1; funext k
  refine given_congr (fun i hi => ?_) _
  by_cases q : i < -(n:ℤ)
  · simp [tail, q]
  · simp only [tail, q, ite_false]
    exact e i (mem_recent.mpr ⟨not_lt.mp q, recent_neg i hi⟩)

/-- The zero side is the one side of the complementary process. -/
theorem upper_swap (h : Strict μ K) (n : ℕ) (ω : ℤ → Bool) :
    upper μ (recent n) ω = 1 - lower (μ.map swap) (recent n) (swap ω) := by
  have ne : Nonempty {E : Finset ℤ // ∀ i ∈ E, i < 0 ∧ i ∉ recent n} := ⟨⟨∅, by simp⟩⟩
  have e (E : {E : Finset ℤ // ∀ i ∈ E, i < 0 ∧ i ∉ recent n}) :
      forced μ (recent n) E false ω = 1 - forced (μ.map swap) (recent n) E true (swap ω) := by
    rw [forced_swap h (Finset.disjoint_right.mpr fun i hi => (E.2 i hi).2)]; ring
  have bdd : BddBelow (Set.range fun E : {E : Finset ℤ // ∀ i ∈ E, i < 0 ∧ i ∉ recent n} =>
      forced (μ.map swap) (recent n) E true (swap ω)) :=
    ⟨0, by rintro _ ⟨E, rfl⟩; exact forced_nonneg _ _ _ _⟩
  have bdd' : BddAbove (Set.range fun E : {E : Finset ℤ // ∀ i ∈ E, i < 0 ∧ i ∉ recent n} =>
      forced μ (recent n) E false ω) :=
    ⟨1, by rintro _ ⟨E, rfl⟩; dsimp only; rw [e]; linarith [forced_nonneg (μ := μ.map swap) (recent n) E.1 true (swap ω)]⟩
  refine le_antisymm (ciSup_le fun E => ?_) ?_
  · rw [e]
    exact sub_le_sub_left (ciInf_le bdd E) 1
  · rw [sub_le_comm]
    refine le_ciInf fun E => ?_
    have := le_ciSup bdd' E
    rw [e] at this
    change 1 - upper μ (recent n) ω ≤ _
    change _ ≤ upper μ (recent n) ω at this
    linarith

lemma pred_swap (h : Strict μ K) (n : ℕ) (ω : ℤ → Bool) :
    pred (μ.map swap) n (swap ω) = 1 - pred μ n ω := by
  have m : MeasurableSet {η : ℤ → Bool | η 0 = true} := meas_site 0 true
  have := h.dpp.prob
  have p := h.word_pos (recent n) ω
  have a : swap ⁻¹' cyl (recent n) (swap ω) = cyl (recent n) ω := by
    ext η
    refine forall₂_congr fun i _ => ?_
    change (!η i) = (!ω i) ↔ η i = ω i
    cases η i <;> cases ω i <;> simp
  rw [pred, pred, given_single, given_single, map_measureReal_apply meas_swap (meas_cyl _ _),
    map_measureReal_apply meas_swap ((meas_cyl _ _).inter m), Set.preimage_inter, a]
  have e : cyl (recent n) ω ∩ swap ⁻¹' {η | η 0 = true} = cyl (recent n) ω \ {η | η 0 = true} := by
    ext η; simp [swap]
  have := measureReal_inter_add_sdiff (μ := μ) (s := cyl (recent n) ω) m
  rw [e]
  field_simp
  linarith

end Past
