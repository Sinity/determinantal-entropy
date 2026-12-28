-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import WeightedReads.Trees

/-! Predictors that read a fixed set of sites, and the existence of a best predictor. -/

open Finset
open scoped ENNReal
noncomputable section
namespace WeightedReads

variable {α : Type*} {n : ℕ} [Fintype α] [Nonempty α]

/-- A function with the properties of a distribution, as a distribution. -/
def toLaw (r : α → ℝ) : PMF α := by
  classical exact
  if h : (∀ a, 0 ≤ r a) ∧ ∑ a, r a = 1 then
    PMF.ofFintype (fun a => ENNReal.ofReal (r a)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => h.1 a, h.2, ENNReal.ofReal_one])
  else PMF.pure (Classical.arbitrary α)

lemma toLaw_apply {r : α → ℝ} (h0 : ∀ a, 0 ≤ r a) (h1 : ∑ a, r a = 1) (a : α) :
    toLaw r a = ENNReal.ofReal (r a) := by
  rw [toLaw, dite_eq_left ⟨h0, h1⟩, PMF.ofFintype_apply]

/-- The conditional law of the symbol at `i` given the symbols in `A`. -/
def given (p : (Fin n → α) → ℝ≥0∞) (A : Finset ℕ) (i : Fin n) (x : Fin n → α) : PMF α :=
  toLaw (ratio (real p) A i x)

/-- The conditional law is the best forecast that knows the symbols in `A`. -/
lemma mul_cost_given {p : (Fin n → α) → ℝ≥0∞} (fin : ∀ x, p x ≠ ∞) {A : Finset ℕ} {i : Fin n}
    (hi : (i : ℕ) ∉ A) (x : Fin n → α) :
    p x * cost (given p A i x) (x i) = p x * surprise p A i x := by
  by_cases hx : p x = 0
  · simp [hx]
  have hx' : 0 < real p x := ENNReal.toReal_pos hx (fin x)
  have m := mass_pos (real_nonneg p) A hx'
  have r : 0 < ratio (real p) A i x (x i) := by
    rw [ratio_self]
    exact div_pos (mass_pos (real_nonneg p) _ hx') m
  have e : given p A i x (x i) = ENNReal.ofReal (ratio (real p) A i x (x i)) :=
    toLaw_apply (ratio_nonneg (real_nonneg p) A i x) (by rw [ratio_sum hi, div_self m.ne']) _
  congr 1
  rw [cost, e, ite_eq_right (ENNReal.ofReal_pos.mpr r).ne', ENNReal.toReal_ofReal r.le, ratio_self, surprise]

/-- Its expected price is the conditional entropy. -/
lemma sum_given {p : (Fin n → α) → ℝ≥0∞} (fin : ∀ x, p x ≠ ∞) {A : Finset ℕ} {i : Fin n}
    (hi : (i : ℕ) ∉ A) :
    ∑ x, p x * cost (given p A i x) (x i) = ENNReal.ofReal (cond (real p) A i) := by
  rw [← sum_surprise fin]
  exact sum_congr rfl fun x _ => mul_cost_given fin hi x

lemma given_loc {p : (Fin n → α) → ℝ≥0∞} {A : Finset ℕ} {i : Fin n} (hi : (i : ℕ) ∉ A)
    {x y : Fin n → α} (h : Agree A x y) : given p A i x = given p A i y := by
  rw [given, given, ratio_loc hi h]

omit [Fintype α] in
/-- Every forecast that depends only on the symbols in `A` is made by a predictor that reads `A`. -/
theorem exists_tree (i : Fin n) (A : Finset ℕ) : ∀ (w : ℕ), A ⊆ range i → A.card ≤ w →
    ∀ φ : (Fin n → α) → PMF α, (∀ x y, Agree A x y → φ x = φ y) →
      ∃ t : Predictor α i w, ∀ x, t.loss x = cost (φ x) (x i) := by
  induction A using Finset.induction_on with
  | empty =>
    intro w _ _ φ loc
    refine ⟨.guess (φ fun _ => Classical.arbitrary α), fun x => ?_⟩
    rw [loc x (fun _ => Classical.arbitrary α) fun _ h => absurd h (notMem_empty _)]
    rfl
  | insert j A hj ih =>
    intro w hA hw φ loc
    obtain ⟨hji, hA⟩ := insert_subset_iff.mp hA
    have hji := mem_range.mp hji
    rw [card_insert_of_notMem hj] at hw
    obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
    let k : Fin n := ⟨j, hji.trans i.2⟩
    have step (a : α) := ih v hA (by omega) (fun x => φ (Function.update x k a)) (fun x y h => by
      refine loc _ _ (agree_insert (i := k).mpr ⟨?_, by simp⟩)
      exact ((agree_update (i := k) hj x a).trans h).trans (agree_update (i := k) hj y a).symm)
    choose next hnext using step
    refine ⟨.read k hji next, fun x => ?_⟩
    change (next (x k)).loss x = _
    rw [hnext, Function.update_eq_self]

/-- Reading the sites in `A` and forecasting the conditional law. -/
theorem leastLoss_le (p : PMF (Fin n → α)) (i : Fin n) {A : Finset ℕ} {w : ℕ} (hA : A ⊆ range i)
    (hw : A.card ≤ w) : leastLoss p i w ≤ ENNReal.ofReal (cond (real p) A i) := by
  have hi : (i : ℕ) ∉ A := fun h => lt_irrefl _ (mem_range.mp (hA h))
  obtain ⟨t, ht⟩ := exists_tree i A w hA hw (given p A i) fun _ _ h => given_loc hi h
  refine (iInf_le _ t).trans_eq ?_
  rw [expectedLoss, tsum_fintype (L := .unconditional _), ← sum_given p.apply_ne_top hi]
  exact sum_congr rfl fun x _ => by rw [ht]

lemma leastLoss_ne_top (p : PMF (Fin n → α)) (i : Fin n) (w : ℕ) : leastLoss p i w ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (leastLoss_le p i (empty_subset _) (Nat.zero_le w))

/-- With the whole past the least expected loss is the conditional entropy. -/
theorem leastLoss_past (p : PMF (Fin n → α)) (i : Fin n) {w : ℕ} (hw : (i : ℕ) ≤ w) :
    leastLoss p i w = ENNReal.ofReal (cond (real p) (range i) i) :=
  (leastLoss_le p i (Subset.refl _) (by simpa using hw)).antisymm (le_iInf fun t => past_le p i t)

omit [Nonempty α] in
/-- To bound all predictors from below it suffices to look at the first step. -/
lemma first_step {p : (Fin n → α) → ℝ≥0∞} {i : Fin n} {v : ℝ≥0∞} {w : ℕ}
    (guess : ∀ f : PMF α, v ≤ ∑ x, p x * cost f (x i))
    (read : ∀ u, w = u + 1 → ∀ j : Fin n, j < i → ∀ next : α → Predictor α i u,
      v ≤ ∑ x, p x * (next (x j)).loss x) (t : Predictor α i w) : v ≤ ∑ x, p x * t.loss x := by
  induction t with
  | guess f => exact guess f
  | read j hj next _ => exact read _ rfl j hj next
  | toss coin next ih =>
    exact (le_toss coin fun k => ih k read).trans_eq
      (sum_toss coin p fun k x => (next k).loss x).symm

/-- There is a best predictor, for every weight on the words. -/
theorem exists_best (i : Fin n) (w : ℕ) : ∀ p : (Fin n → α) → ℝ≥0∞, (∀ x, p x ≠ ∞) →
    ∃ t : Predictor α i w, ∀ s : Predictor α i w, ∑ x, p x * t.loss x ≤ ∑ x, p x * s.loss x := by
  have forecast (p : (Fin n → α) → ℝ≥0∞) (fin : ∀ x, p x ≠ ∞) :
      ∃ g : PMF α, ∀ f : PMF α, ∑ x, p x * cost g (x i) ≤ ∑ x, p x * cost f (x i) := by
    refine ⟨given p ∅ i fun _ => Classical.arbitrary α, fun f => ?_⟩
    refine le_trans (le_of_eq ?_) (surprise_le fin ∅ i (fun _ => f) fun _ _ _ => rfl)
    rw [sum_surprise fin, ← sum_given fin (notMem_empty _)]
    refine sum_congr rfl fun x _ => ?_
    rw [given_loc (notMem_empty _) fun _ h => absurd h (notMem_empty _)]
  induction w with
  | zero =>
    intro p fin
    obtain ⟨g, hg⟩ := forecast p fin
    exact ⟨.guess g, first_step hg fun u hu => absurd hu (Nat.succ_ne_zero u).symm⟩
  | succ w ih =>
    intro p fin
    obtain ⟨g, hg⟩ := forecast p fin
    choose best hbest using fun (j : Fin n) (a : α) =>
      ih (({x : Fin n → α | x j = a} : Set _).indicator p) (indicator_fin fin _)
    let cand : Option {j : Fin n // j < i} → Predictor α i (w + 1)
      | none => .guess g
      | some j => .read j.1 j.2 (best j.1)
    obtain ⟨m, hm⟩ := Finite.exists_min fun c => ∑ x, p x * (cand c).loss x
    refine ⟨cand m, first_step (fun f => (hm none).trans (hg f)) fun u hu j hj next => ?_⟩
    obtain rfl : u = w := by omega
    refine (hm (some ⟨j, hj⟩)).trans ?_
    have s (h : α → (Fin n → α) → ℝ≥0∞) := sum_read p Set.univ j h
    simp only [Set.univ_inter, Set.indicator_univ] at s
    change ∑ x, p x * (best j (x j)).loss x ≤ _
    rw [← s fun a x => (best j a).loss x, ← s fun a x => (next a).loss x]
    exact sum_le_sum fun a _ => hbest j a (next a)

/-- The least expected loss is attained. -/
theorem leastLoss_attained (p : PMF (Fin n → α)) (i : Fin n) (w : ℕ) :
    ∃ t : Predictor α i w, expectedLoss p t = leastLoss p i w := by
  obtain ⟨t, ht⟩ := exists_best i w p p.apply_ne_top
  refine ⟨t, le_antisymm (le_iInf fun s => ?_) (iInf_le _ t)⟩
  simpa only [expectedLoss, tsum_fintype (L := .unconditional _)] using ht s

end WeightedReads
