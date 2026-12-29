-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction.Cylinder

/-! Negative regression for the event that a finite set is occupied. Turning zeros of the observed
    word into ones, or observing further ones, lowers its conditional probability. -/
noncomputable section
namespace Prediction
open MeasureTheory Finset

variable {V : Type} [DecidableEq V]

/-- Every site of E is occupied. -/
def ones (E : Finset V) : Set (V → Bool) := {ω | ∀ i ∈ E, ω i = true}

omit [DecidableEq V] in
lemma meas_ones (E : Finset V) : MeasurableSet (ones E) := meas_cyl E fun _ => true

lemma ones_insert (E : Finset V) (i : V) : ones (insert i E) = ones E ∩ {ω | ω i = true} :=
  cyl_insert E i fun _ => true

/-- The word x with ones written on T. -/
def fill (T : Finset V) (x : V → Bool) : V → Bool := fun i => if i ∈ T then true else x i

lemma fill_empty (x : V → Bool) : fill ∅ x = x := by funext i; simp [fill]

lemma fill_insert (T : Finset V) (i : V) (x : V → Bool) :
    fill (insert i T) x = fun j => if j = i then true else fill T x j := by
  funext j
  by_cases h : j = i <;> simp [fill, h]

lemma cyl_fill {F E : Finset V} (h : Disjoint F E) (x : V → Bool) :
    cyl (F ∪ E) (fill E x) = cyl F x ∩ ones E := by
  have a : cyl F (fill E x) = cyl F x :=
    cyl_congr fun i hi => by simp [fill, Finset.disjoint_left.mp h hi]
  have b : cyl E (fill E x) = ones E := cyl_congr fun i hi => by simp [fill, hi]
  rw [cyl_union, a, b]

/-- Conditional probability that E is occupied, given the word x on F. -/
def given (μ : Measure (V → Bool)) (F : Finset V) (x : V → Bool) (E : Finset V) : ℝ :=
  μ.real (cyl F x ∩ ones E) / μ.real (cyl F x)

variable {μ : Measure (V → Bool)} {K : V → V → ℂ} (h : Strict μ K)
include h

lemma Strict.site_split (F : Finset V) (x : V → Bool) (i : V) (A : Set (V → Bool)) :
    μ.real (cyl F x ∩ A) = μ.real (cyl F x ∩ {ω | ω i = true} ∩ A) +
      μ.real (cyl F x ∩ {ω | ω i = false} ∩ A) := by
  have := h.dpp.prob
  have e : cyl F x ∩ {ω | ω i = false} ∩ A = (cyl F x ∩ A) \ {ω | ω i = true} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, Bool.not_eq_true]; tauto
  have e' : cyl F x ∩ {ω | ω i = true} ∩ A = (cyl F x ∩ A) ∩ {ω | ω i = true} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [e, e', measureReal_inter_add_sdiff (meas_site i true)]

/-- An additional one at a site i lowers the conditional probability of an occupied set. -/
theorem Strict.one_more {F E : Finset V} (hFE : Disjoint F E) (x : V → Bool) {i : V} (hF : i ∉ F)
    (hE : i ∉ E) :
    μ.real (cyl F x ∩ {ω | ω i = true} ∩ ones E) * μ.real (cyl F x) ≤
      μ.real (cyl F x ∩ {ω | ω i = true}) * μ.real (cyl F x ∩ ones E) := by
  induction E using Finset.induction_on with
  | empty => simp [ones]
  | @insert j E hj ih =>
    obtain ⟨hij, hE⟩ : i ≠ j ∧ i ∉ E := by simpa using hE
    have hFj : j ∉ F := fun q => Finset.disjoint_left.mp hFE q (mem_insert_self j E)
    have hd : Disjoint F E := hFE.mono_right (subset_insert j E)
    have ih := ih hd hE
    have p := pair h.herm h.dpp (F ∪ E) (fill E x) hij (by simp [hF, hE]) (by simp [hFj, hj])
    have pos := h.word_pos (F ∪ E) (fill E x)
    rw [cyl_fill hd] at p pos
    rw [ones_insert]
    have e1 : cyl F x ∩ {ω | ω i = true} ∩ (ones E ∩ {ω | ω j = true}) =
        cyl F x ∩ ones E ∩ {ω | ω i = true} ∩ {ω | ω j = true} := by
      ext ω; simp only [Set.mem_inter_iff]; tauto
    have e2 : cyl F x ∩ {ω | ω i = true} ∩ ones E = cyl F x ∩ ones E ∩ {ω | ω i = true} := by
      ext ω; simp only [Set.mem_inter_iff]; tauto
    rw [e2] at ih
    rw [e1, ← Set.inter_assoc]
    refine le_of_mul_le_mul_right ?_ pos
    have n1 : 0 ≤ μ.real (cyl F x) := measureReal_nonneg
    have n2 : 0 ≤ μ.real (cyl F x ∩ ones E ∩ {ω | ω j = true}) := measureReal_nonneg
    nlinarith [mul_le_mul_of_nonneg_right p n1, mul_le_mul_of_nonneg_right ih n2]

/-- Observing further ones lowers the conditional probability. -/
theorem Strict.extend {F E : Finset V} (hFE : Disjoint F E) (x : V → Bool) {T : Finset V}
    (hF : Disjoint F T) (hE : Disjoint E T) : given μ (F ∪ T) (fill T x) E ≤ given μ F x E := by
  induction T using Finset.induction_on with
  | empty => rw [fill_empty, union_empty]
  | @insert i T hi ih =>
    have hd : Disjoint F T := hF.mono_right (subset_insert i T)
    have he : Disjoint E T := hE.mono_right (subset_insert i T)
    refine le_trans ?_ (ih hd he)
    have hiF : i ∉ F ∪ T := by
      simp only [mem_union, hi, or_false]
      exact fun q => Finset.disjoint_left.mp hF q (mem_insert_self i T)
    have hiE : i ∉ E := fun q => Finset.disjoint_left.mp hE q (mem_insert_self i T)
    have one := h.one_more (F := F ∪ T) (E := E) (disjoint_union_left.mpr ⟨hFE, he.symm⟩)
      (fill T x) hiF hiE
    have e : cyl (F ∪ insert i T) (fill (insert i T) x) =
        cyl (F ∪ T) (fill T x) ∩ {ω | ω i = true} := by
      rw [union_insert, cyl_insert, fill_insert]
      congr 1
      · refine cyl_congr fun j hj => ?_
        rw [ite_eq_right fun q : j = i => hiF (q ▸ hj)]
      · simp
    have p1 := h.word_pos (F ∪ insert i T) (fill (insert i T) x)
    have p2 := h.word_pos (F ∪ T) (fill T x)
    unfold given
    rw [e] at p1 ⊢
    rw [div_le_div_iff₀ p1 p2]
    linarith

/-- Turning zeros of the observed word into ones lowers the conditional probability. -/
theorem Strict.flip {F E : Finset V} (hFE : Disjoint F E) (x : V → Bool) {T : Finset V}
    (hT : T ⊆ F) : given μ F (fill T x) E ≤ given μ F x E := by
  induction T using Finset.induction_on with
  | empty => rw [fill_empty]
  | @insert i T hi ih =>
    have hiF : i ∈ F := hT (mem_insert_self i T)
    refine le_trans ?_ (ih ((subset_insert i T).trans hT))
    set y := fill T x
    have hd : Disjoint (F.erase i) E := hFE.mono_left (erase_subset i F)
    have e (z : V → Bool) : cyl F z = cyl (F.erase i) z ∩ {ω | ω i = z i} := by
      rw [← cyl_insert, insert_erase hiF]
    have e1 : cyl F (fill (insert i T) x) = cyl (F.erase i) y ∩ {ω | ω i = true} := by
      rw [e, fill_insert]
      congr 1
      · exact cyl_congr fun j hj => ite_eq_right (ne_of_mem_erase hj)
      · simp
    cases hy : y i
    · have one := h.one_more hd y (notMem_erase i F) (Finset.disjoint_left.mp hFE hiF)
      have s1 := h.site_split (F.erase i) y i Set.univ
      have s2 := h.site_split (F.erase i) y i (ones E)
      simp only [Set.inter_univ] at s1
      have p1 := h.word_pos F (fill (insert i T) x)
      have p2 := h.word_pos F y
      have e2 : cyl F y = cyl (F.erase i) y ∩ {ω | ω i = false} := by rw [e, hy]
      unfold given
      rw [e1] at p1 ⊢
      rw [e2] at p2 ⊢
      rw [div_le_div_iff₀ p1 p2]
      rw [s1, s2] at one
      linarith
    · have : cyl F (fill (insert i T) x) = cyl F y := by rw [e1, e, hy]
      unfold given
      rw [this]

omit h in
lemma fill_ones (F : Finset V) (x : V → Bool) : cyl F (fill F x) = ones F :=
  cyl_congr fun i hi => by simp [fill, hi]

omit h [DecidableEq V] in
lemma given_nonneg (F : Finset V) (x : V → Bool) (E : Finset V) : 0 ≤ given μ F x E := by
  unfold given; positivity

lemma Strict.given_le_one (F : Finset V) (x : V → Bool) (E : Finset V) : given μ F x E ≤ 1 := by
  have := h.dpp.prob
  exact div_le_one_of_le₀ (measureReal_mono Set.inter_subset_left) measureReal_nonneg

lemma Strict.given_pos {F E : Finset V} (hd : Disjoint F E) (x : V → Bool) :
    0 < given μ F x E := by
  refine div_pos ?_ (h.word_pos F x)
  rw [← cyl_fill hd]; exact h.word_pos _ _

end Prediction
