-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import WeightedReads.Blocks

/-! The excess of the block law: one symbol at the right end of every interval, and `0` elsewhere. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace WeightedReads

variable {α : Type*} {n : ℕ} [Fintype α]

/-- `log₂ |α|`. -/
def full (α : Type*) [Fintype α] : ℝ := Real.logb 2 (Fintype.card α)

/-- The prices of all symbols add up to at least `|α| log₂ |α|`. -/
lemma sum_cost_ge [Nonempty α] (f : PMF α) :
    (Fintype.card α : ℝ≥0∞) * ENNReal.ofReal (full α) ≤ ∑ a, cost f a := by
  by_cases pos : ∀ a, f a ≠ 0
  · have q : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have e : ∑ a, cost f a = ENNReal.ofReal (∑ a, -Real.logb 2 (f a).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun a _ => bits_nonneg f a]
      exact sum_congr rfl fun a _ => ite_eq_right (pos a)
    rw [e, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul q.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have one : ∑ a, (f a).toReal = 1 := by
      rw [← ENNReal.toReal_sum fun a _ => f.apply_ne_top a, ← tsum_fintype (L := .unconditional _),
        f.tsum_coe, ENNReal.toReal_one]
    have point (a : α) : (Real.log (Fintype.card α) + 1 - Fintype.card α * (f a).toReal) / Real.log 2 ≤
        -Real.logb 2 (f a).toReal := by
      have fa : 0 < (f a).toReal := ENNReal.toReal_pos (pos a) (f.apply_ne_top a)
      have k := Real.log_le_sub_one_of_pos (mul_pos q fa)
      rw [Real.log_mul q.ne' fa.ne'] at k
      rw [Real.logb, ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) l2.le
    refine le_trans (le_of_eq ?_) (sum_le_sum fun a _ => point a)
    rw [← sum_div, sum_sub_distrib, ← mul_sum, one, sum_const, card_univ, nsmul_eq_mul, full, Real.logb]
    ring
  · push Not at pos
    obtain ⟨a, ha⟩ := pos
    refine le_top.trans_eq (Eq.symm (ENNReal.sum_eq_top.mpr ⟨a, mem_univ _, ?_⟩))
    rw [cost, ite_eq_left ha]

variable [AddCommGroup α] {w : Fin n → ℕ} {S : Finset (Fin n)}

/-- If the symbol at `i` can be shifted by code words that vanish on `A`, then the symbols in `A` say
nothing about it. -/
lemma shift_lower {i : Fin n} {A : Finset ℕ} (v : α → Fin n → α) (hv : ∀ g, v g ∈ code α w S)
    (hi : ∀ g, v g i = g) (h0 : ∀ g, ∀ k : Fin n, (k : ℕ) ∈ A → v g k = 0) {E : Set (Fin n → α)}
    (hE : Local A E) (f : PMF α) :
    ∑ x, E.indicator (blockLaw α w S) x * ENNReal.ofReal (full α) ≤
      ∑ x, E.indicator (blockLaw α w S) x * cost f (x i) := by
  classical
  set p := blockLaw α w S
  have q0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have q1 : (Fintype.card α : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have mem (g : α) (x : Fin n → α) : x + v g ∈ E ↔ x ∈ E := by
    have a : Agree A (x + v g) x := fun k hk => by simp [h0 g k hk]
    exact ⟨hE _ _ a, hE _ _ a.symm⟩
  have shift (g : α) : ∑ x, E.indicator p x * cost f (x i) = ∑ x, E.indicator p x * cost f (x i + g) := by
    rw [← Equiv.sum_comp (Equiv.addRight (v g))]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, Set.indicator_apply, mem, Pi.add_apply, hi]
    rw [blockLaw_add (hv g)]
  refine (ENNReal.mul_le_mul_iff_right q0 q1).mp ?_
  calc (Fintype.card α : ℝ≥0∞) * ∑ x, E.indicator p x * ENNReal.ofReal (full α)
      = ∑ x, E.indicator p x * ((Fintype.card α : ℝ≥0∞) * ENNReal.ofReal (full α)) := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => mul_left_comm _ _ _
    _ ≤ ∑ x, E.indicator p x * ∑ g, cost f (x i + g) := by
        refine sum_le_sum fun x _ => mul_le_mul_right ((sum_cost_ge f).trans_eq ?_) _
        exact (Equiv.sum_comp (Equiv.addLeft (x i)) fun a => cost f a).symm
    _ = ∑ g, ∑ x, E.indicator p x * cost f (x i + g) := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => mul_sum _ _ _
    _ = _ := by
        rw [← sum_congr rfl fun g _ => shift g, sum_const, card_univ, nsmul_eq_mul]

omit [AddCommGroup α] in
lemma expectedLoss_const (p : PMF (Fin n → α)) (v : ℝ≥0∞) :
    ∑ x, (Set.univ : Set (Fin n → α)).indicator p x * v = v := by
  rw [← sum_mul]
  simp only [Set.indicator_univ]
  rw [← tsum_fintype (L := .unconditional _), p.tsum_coe, one_mul]

/-- Moving a unit from one site to another one in the same interval gives a code word. -/
lemma move_mem [DecidableEq (Fin n)] (hS : Family w S) {i k l : Fin n} (hi : i ∈ S) (hk : k ∈ block w i)
    (hl : l ∈ block w i) (g : α) : Pi.single k g - Pi.single l g ∈ code α w S := by
  refine mem_code.mpr fun j hj => ?_
  simp only [Pi.sub_apply, sum_sub_distrib, Pi.single_apply, sum_ite_eq']
  by_cases h : j = i
  · subst h
    rw [ite_eq_left hk, ite_eq_left hl, sub_self]
  · rw [ite_eq_right fun h' => h (hS.unique hj hi h' hk), ite_eq_right fun h' => h (hS.unique hj hi h' hl),
      sub_self]

/-- At the right end of an interval every predictor with the given budget pays a whole symbol. -/
theorem full_le_end (hS : Family w S) {i : Fin n} (hi : i ∈ S) (t : Predictor α i (w i)) :
    ENNReal.ofReal (full α) ≤ expectedLoss (blockLaw α w S) t := by
  classical
  have h := tree_lower (blockLaw α w S) i (fun A v E => if A.card + v ≤ w i then
      ∑ x, E.indicator (blockLaw α w S) x * ENNReal.ofReal (full α) else 0) ?_ ?_
    t ∅ Set.univ (empty_subset _) local_univ
  · rw [← expectedLoss_eq, ite_eq_left (by simp), expectedLoss_const] at h
    exact h
  · intro A v E hA hE f
    split
    next hc =>
      obtain ⟨l, hl, hlA⟩ : ∃ l ∈ Ico ((i : ℕ) - (w i + 1)) i, l ∉ A := by
        by_contra! h
        have := card_le_card (show Ico ((i : ℕ) - (w i + 1)) i ⊆ A from h)
        have := hS.1 i hi
        simp only [Nat.card_Ico] at *
        omega
      rw [mem_Ico] at hl
      let k : Fin n := ⟨l, hl.2.trans i.2⟩
      have hki : k ≠ i := fun h => by
        have : l = i := congrArg Fin.val h
        omega
      have hiA : (i : ℕ) ∉ A := fun h => lt_irrefl _ (mem_range.mp (hA h))
      refine shift_lower (fun g : α => (Pi.single i g - Pi.single k g : Fin n → α))
        (move_mem hS hi (self_mem_block w i) (mem_block.mpr ⟨hl.1, hl.2.le⟩))
        (fun g => by simp [hki.symm]) (fun g j hj => ?_) hE f
      have j1 : j ≠ i := by rintro rfl; exact hiA hj
      have j2 : j ≠ k := by rintro rfl; exact hlA hj
      simp [j1, j2]
    next => exact zero_le
  · intro A v E j hA hE hj
    by_cases hc : A.card + (v + 1) ≤ w i
    · have hc' : (insert (j : ℕ) A).card + v ≤ w i := by
        have := card_insert_le (j : ℕ) A
        omega
      simp only [ite_eq_left hc, ite_eq_left hc']
      exact (sum_read (blockLaw α w S) E j fun _ _ => ENNReal.ofReal (full α)).ge
    · rw [ite_eq_right hc]
      exact zero_le

/-- At every other site no predictor learns anything. -/
theorem full_le_other (hS : Family w S) {i : Fin n} (hi : i ∉ S) {v : ℕ} (t : Predictor α i v) :
    ENNReal.ofReal (full α) ≤ expectedLoss (blockLaw α w S) t := by
  classical
  have h := tree_lower (blockLaw α w S) i (fun _ _ E =>
      ∑ x, E.indicator (blockLaw α w S) x * ENNReal.ofReal (full α)) ?_
    (fun A _ E j _ _ _ => (sum_read (blockLaw α w S) E j fun _ _ => ENNReal.ofReal (full α)).ge)
    t ∅ Set.univ (empty_subset _) local_univ
  · rwa [← expectedLoss_eq, expectedLoss_const] at h
  · intro A _ E hA hE f
    have hiA : (i : ℕ) ∉ A := fun h => lt_irrefl _ (mem_range.mp (hA h))
    have hne {j : Fin n} (hj : (j : ℕ) ∈ A) : j ≠ i := by rintro rfl; exact hiA hj
    by_cases hb : ∃ k ∈ S, i ∈ block w k
    · obtain ⟨k, hk, hik⟩ := hb
      have hki : k ≠ i := by rintro rfl; exact hi hk
      have lt : (i : ℕ) < k := lt_of_le_of_ne (mem_block.mp hik).2 fun h => hki (Fin.ext h.symm)
      refine shift_lower (fun g : α => (Pi.single i g - Pi.single k g : Fin n → α))
        (move_mem hS hk hik (self_mem_block w k)) (fun g => by simp [hki.symm]) (fun g j hj => ?_) hE f
      have j2 : j ≠ k := by
        rintro rfl
        have := mem_range.mp (hA hj)
        omega
      simp [hne hj, j2]
    · push Not at hb
      refine shift_lower (fun g : α => (Pi.single i g : Fin n → α)) (fun g => mem_code.mpr fun k hk => ?_)
        (fun g => by simp) (fun g j hj => by simp [hne hj]) hE f
      simp only [Pi.single_apply, sum_ite_eq', ite_eq_right (hb k hk)]

/-- The past determines the symbol at the right end of an interval. -/
lemma cond_end {i : Fin n} (hi : i ∈ S) :
    cond (real (blockLaw α w S)) (range i) i = 0 := by
  classical
  rw [cond_eq (real_nonneg _)]
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : x ∈ code α w S
  · have m : mass (real (blockLaw α w S)) (insert (i : ℕ) (range i)) x =
        mass (real (blockLaw α w S)) (range i) x := by
      refine sum_subset (fun y hy => ?_) fun y hy hy' => ?_
      · simp only [mem_filter, mem_univ, true_and] at hy ⊢
        exact hy.mono (subset_insert _ _)
      · simp only [mem_filter, mem_univ, true_and, agree_insert, not_and] at hy hy'
        have : y ∉ code α w S := fun hc => hy' hy <| by
          have a := mem_code.mp hx i hi
          have b := mem_code.mp hc i hi
          rw [← add_sum_erase _ _ (self_mem_block w i)] at a b
          have c : ∑ k ∈ (block w i).erase i, y k = ∑ k ∈ (block w i).erase i, x k :=
            sum_congr rfl fun k hk => by
              obtain ⟨h1, h2⟩ := mem_erase.mp hk
              refine hy k (mem_range.mpr (lt_of_le_of_ne (mem_block.mp h2).2 fun h => h1 (Fin.ext h)))
          rw [c] at b
          exact add_right_cancel (b.trans a.symm)
        simp [real, blockLaw_apply, this]
    rw [m]
    have pos : 0 < mass (real (blockLaw α w S)) (range i) x := by
      refine mass_pos (real_nonneg _) _ (ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _))
      rw [blockLaw_apply, ite_eq_left hx]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    rw [div_self pos.ne']
    simp
  · simp [real, blockLaw_apply, hx]

lemma leastLoss_le_full (p : PMF (Fin n → α)) (i : Fin n) (v : ℕ) :
    leastLoss p i v ≤ ENNReal.ofReal (full α) :=
  (leastLoss_le p i (empty_subset _) (Nat.zero_le v)).trans
    (ENNReal.ofReal_le_ofReal (cond_le_log (real_nonneg p) (real_sum p) ∅ i))

lemma full_nonneg : 0 ≤ full α :=
  Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos (α := α))

/-- **Lemma 7 for the budgets `w`.** The excess of the block law. -/
theorem excess_blockLaw (hS : Family w S) (i : Fin n) :
    excess (blockLaw α w S) i (w i) = if i ∈ S then full α else 0 := by
  classical
  split
  next hi =>
    rw [excess, pastEntropy_eq, cond_end hi, sub_zero,
      (leastLoss_le_full _ i _).antisymm (le_iInf fun t => full_le_end hS hi t),
      ENNReal.toReal_ofReal full_nonneg]
  next hi =>
    refine le_antisymm ?_ (excess_nonneg _ _ _)
    have a : full α ≤ cond (real (blockLaw α w S)) (range i) i := by
      have := le_iInf fun t : Predictor α i i => full_le_other hS hi t
      rw [← leastLoss, leastLoss_past _ i le_rfl] at this
      exact (ENNReal.ofReal_le_ofReal_iff (cond_nonneg (real_nonneg _) _ _)).mp this
    have b : (leastLoss (blockLaw α w S) i (w i)).toReal ≤ full α :=
      ENNReal.toReal_le_of_le_ofReal full_nonneg (leastLoss_le_full _ i _)
    rw [excess, pastEntropy_eq]
    linarith

end WeightedReads
