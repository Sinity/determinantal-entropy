-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import WeightedReads.Gibbs

/-! Entropies of marginals in bits, and the load of one site. -/

open Finset
noncomputable section
namespace WeightedReads

variable {α : Type*} {n : ℕ} [Fintype α] {μ : (Fin n → α) → ℝ}

/-- `H(X_j, j ∈ A)`. -/
def ent (μ : (Fin n → α) → ℝ) (A : Finset ℕ) : ℝ := ∑ x, μ x * -Real.logb 2 (mass μ A x)

/-- `H(X_b ∣ X_j, j ∈ A)`. -/
def cond (μ : (Fin n → α) → ℝ) (A : Finset ℕ) (b : ℕ) : ℝ := ent μ (insert b A) - ent μ A

lemma cond_eq (h0 : ∀ x, 0 ≤ μ x) (A : Finset ℕ) (b : ℕ) :
    cond μ A b = ∑ x, μ x * -Real.logb 2 (mass μ (insert b A) x / mass μ A x) := by
  unfold cond ent
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases (h0 x).eq_or_lt with e | hx
  · simp [← e]
  rw [Real.logb_div (mass_pos h0 _ hx).ne' (mass_pos h0 _ hx).ne']
  ring

lemma cond_nonneg (h0 : ∀ x, 0 ≤ μ x) (A : Finset ℕ) (b : ℕ) : 0 ≤ cond μ A b := by
  rw [cond_eq h0]
  refine sum_nonneg fun x _ => ?_
  rcases (h0 x).eq_or_lt with e | hx
  · simp [← e]
  refine mul_nonneg hx.le (neg_nonneg.mpr (Real.logb_nonpos one_lt_two ?_ ?_))
  · exact div_nonneg (mass_nonneg h0 _ _) (mass_nonneg h0 _ _)
  · exact div_le_one_of_le₀ (mass_anti h0 (subset_insert _ _) x) (mass_nonneg h0 _ _)

/-- The conditional weights given the symbols in `A`. -/
def ratio (μ : (Fin n → α) → ℝ) (A : Finset ℕ) (i : Fin n) (x : Fin n → α) (a : α) : ℝ :=
  mass μ (insert (i : ℕ) A) (Function.update x i a) / mass μ A x

omit [Fintype α] in
lemma agree_update {A : Finset ℕ} {i : Fin n} (hi : (i : ℕ) ∉ A) (x : Fin n → α)
    (a : α) : Agree A (Function.update x i a) x := fun j hj => by
  rw [Function.update_of_ne]
  rintro rfl
  exact hi hj

lemma ratio_loc {A : Finset ℕ} {i : Fin n} (hi : (i : ℕ) ∉ A) {x y : Fin n → α} (h : Agree A x y) :
    ratio μ A i x = ratio μ A i y := by
  classical
  funext a
  unfold ratio
  rw [mass_congr h]
  congr 1
  refine mass_congr (agree_insert.mpr ⟨?_, by simp⟩)
  exact ((agree_update hi x a).trans h).trans (agree_update hi y a).symm

lemma ratio_self {A : Finset ℕ} {i : Fin n} (x : Fin n → α) :
    ratio μ A i x (x i) = mass μ (insert (i : ℕ) A) x / mass μ A x := by
  classical
  simp [ratio]

lemma ratio_nonneg (h0 : ∀ x, 0 ≤ μ x) (A : Finset ℕ) (i : Fin n) (x : Fin n → α) (a : α) :
    0 ≤ ratio μ A i x a := div_nonneg (mass_nonneg h0 _ _) (mass_nonneg h0 _ _)

lemma ratio_sum {A : Finset ℕ} {i : Fin n} (hi : (i : ℕ) ∉ A) (x : Fin n → α) :
    ∑ a, ratio μ A i x a = mass μ A x / mass μ A x := by
  classical
  unfold ratio
  rw [← sum_div, (mass_split A i x).resolve_right hi]

/-- Conditioning on more symbols does not increase the entropy. -/
theorem cond_anti (h0 : ∀ x, 0 ≤ μ x) {A B : Finset ℕ} (hab : A ⊆ B) (b : ℕ) :
    cond μ B b ≤ cond μ A b := by
  by_cases hB : b ∈ B
  · rw [cond, insert_eq_of_mem hB, sub_self]
    exact cond_nonneg h0 A b
  have hA : b ∉ A := fun h => hB (hab h)
  by_cases hb : b < n
  · let i : Fin n := ⟨b, hb⟩
    rw [cond_eq h0, cond_eq h0]
    have g := gibbs h0 B i (ratio μ A i) (ratio_nonneg h0 A i)
      (fun x => (ratio_sum (i := i) hA x).trans_le (div_self_le_one _))
      (fun x y h => ratio_loc (i := i) hA (h.mono hab))
      (fun x hx => by rw [ratio_self]; exact div_pos (mass_pos h0 _ hx) (mass_pos h0 _ hx))
    simpa only [ratio_self] using g
  · have e (D : Finset ℕ) : cond μ D b = 0 := by
      have (x : Fin n → α) : mass μ (insert b D) x = mass μ D x := by
        classical
        unfold mass
        congr 1
        ext y
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun h => h.mono (subset_insert _ _), fun h j hj => h j ((mem_insert.mp hj).resolve_left ?_)⟩
        have := j.2
        omega
      simp [cond, ent, this]
    rw [e, e]

/-- One symbol has at most `log₂ |α|` bits. -/
lemma cond_le_log [Nonempty α] (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (A : Finset ℕ) (i : Fin n) :
    cond μ A i ≤ Real.logb 2 (Fintype.card α) := by
  have q : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [cond_eq h0]
  refine (gibbs h0 A i (fun _ _ => (Fintype.card α : ℝ)⁻¹) (fun _ _ => (inv_pos.mpr q).le)
    (fun _ => ?_) (fun _ _ _ => rfl) fun _ _ => inv_pos.mpr q).trans_eq ?_
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ q.ne']
  · rw [← sum_mul, h1, one_mul, Real.logb_inv, neg_neg]

lemma ent_empty (h1 : ∑ x, μ x = 1) : ent μ ∅ = 0 := by
  simp [ent, mass_empty, h1]

lemma ent_mono (h0 : ∀ x, 0 ≤ μ x) {A B : Finset ℕ} (hab : A ⊆ B) : ent μ A ≤ ent μ B := by
  refine sum_le_sum fun x _ => ?_
  rcases (h0 x).eq_or_lt with e | hx
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (neg_le_neg
    (Real.logb_le_logb_of_le one_lt_two (mass_pos h0 B hx) (mass_anti h0 hab x))) hx.le

/-- Independence of two groups of symbols, in terms of weights. -/
def Split (μ : (Fin n → α) → ℝ) (A B : Finset ℕ) : Prop :=
  ∀ x, mass μ (A ∪ B) x = mass μ A x * mass μ B x

lemma ent_union (h0 : ∀ x, 0 ≤ μ x) {A B : Finset ℕ} (h : Split μ A B) :
    ent μ (A ∪ B) = ent μ A + ent μ B := by
  unfold ent
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases (h0 x).eq_or_lt with e | hx
  · simp [← e]
  rw [h x, Real.logb_mul (mass_pos h0 _ hx).ne' (mass_pos h0 _ hx).ne']
  ring

/-- What the predictor at `b` loses if it sees only the last `w` symbols instead of all. -/
def gap (μ : (Fin n → α) → ℝ) (w b : ℕ) : ℝ := cond μ (Ico (b - w) b) b - cond μ (range b) b

lemma gap_nonneg (h0 : ∀ x, 0 ≤ μ x) (w b : ℕ) : 0 ≤ gap μ w b :=
  sub_nonneg.mpr (cond_anti h0 (fun _ hj => mem_range.mpr (mem_Ico.mp hj).2) b)

lemma gap_eq_zero {w b : ℕ} (h : b ≤ w) : gap μ w b = 0 := by
  rw [gap, Nat.sub_eq_zero_of_le h, ← range_eq_Ico, sub_self]

lemma sum_cond (l m : ℕ) (hlm : l ≤ m) : ∑ b ∈ Ico l m, cond μ (Ico l b) b = ent μ (Ico l m) - ent μ ∅ := by
  induction m, hlm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ico_succ_top hm, ih, cond, Nat.Ico_succ_right_eq_insert_Ico hm]
    ring

/-- **Load of one site.** If the two sides of `t` are independent, then the losses at the sites whose
missing past contains `t` add up to at most one symbol. -/
theorem load [Nonempty α] (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) (t : Fin n)
    (hs : Split μ (range t) (Ico (t + 1) n)) (E : Finset ℕ) (w : ℕ → ℕ) (hE : ∀ b ∈ E, b < n)
    (ht : ∀ b ∈ E, b - w b ≤ t + 1 ∧ (t : ℕ) ≤ b) :
    ∑ b ∈ E, gap μ (w b) b ≤ Real.logb 2 (Fintype.card α) := by
  have htn : (t : ℕ) < n := t.2
  let g (b : ℕ) : ℝ := cond μ (Ico (t + 1) b) b - cond μ (range b) b
  have g0 (b : ℕ) : 0 ≤ g b :=
    sub_nonneg.mpr (cond_anti h0 (fun _ hj => mem_range.mpr (mem_Ico.mp hj).2) b)
  calc ∑ b ∈ E, gap μ (w b) b ≤ ∑ b ∈ E, g b := sum_le_sum fun b hb =>
        sub_le_sub_right (cond_anti h0 (Ico_subset_Ico_left (ht b hb).1) b) _
    _ ≤ ∑ b ∈ Ico (t : ℕ) n, g b := sum_le_sum_of_subset_of_nonneg
        (fun b hb => mem_Ico.mpr ⟨(ht b hb).2, hE b hb⟩) fun b _ _ => g0 b
    _ = cond μ ∅ t + (ent μ (Ico (t + 1) n) + ent μ (range t) - ent μ (range n)) := by
        have a : ∑ b ∈ Ico (t : ℕ) n, cond μ (range b) b = ent μ (range n) - ent μ (range t) := by
          have := sum_Ico_sub (fun b => ent μ (range b)) htn.le
          rw [← this]
          exact sum_congr rfl fun b _ => by rw [cond, range_add_one]
        have b : ∑ b ∈ Ico (t : ℕ) n, cond μ (Ico (t + 1) b) b = cond μ ∅ t + ent μ (Ico (t + 1) n) := by
          rw [sum_eq_sum_Ico_succ_bot htn, sum_cond (t + 1) n htn, ent_empty h1, sub_zero]
          simp
        rw [sum_sub_distrib, a, b]
        ring
    _ ≤ cond μ ∅ t := by
        have u := ent_union h0 hs
        have v : ent μ (range t ∪ Ico (t + 1) n) ≤ ent μ (range n) := ent_mono h0 (by
          intro j hj
          simp only [mem_union, mem_range, mem_Ico] at hj ⊢
          omega)
        linarith
    _ ≤ _ := cond_le_log h0 h1 ∅ t

end WeightedReads
