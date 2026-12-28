import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! A translation-invariant set function with decreasing nonnegative increments has one rate along
    all Folner sequences. No independence, mixing or determinantal input. -/
noncomputable section
namespace Entropy
open Finset Filter Topology
variable {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]

def slide (u : V) (F : Finset V) : Finset V := F.map (Equiv.addRight u).toEmbedding

lemma mem_slide {u x : V} {F : Finset V} : x ∈ slide u F ↔ x - u ∈ F := by
  simp only [slide, mem_map_equiv]
  rw [Equiv.addRight_symm]; simp [sub_eq_add_neg]

lemma slide_insert (u x : V) (F : Finset V) : slide u (insert x F) = insert (x + u) (slide u F) := by
  simp [slide, map_insert]

/-- The assumptions satisfied by Shannon entropy of finite marginals of a stationary process. -/
structure Sub (E : Finset V → ℝ) (l : ℝ) : Prop where
  empty : E ∅ = 0
  mono : ∀ (B : Finset V) (x : V), x ∉ B → E B ≤ E (insert x B)
  sub : ∀ (A B : Finset V) (x : V), A ⊆ B → x ∉ B →
    E (insert x B) - E B ≤ E (insert x A) - E A
  inv : ∀ (F : Finset V) (u : V), E (slide u F) = E F
  one : ∀ x : V, E {x} ≤ l

variable {E : Finset V → ℝ} {l : ℝ}

/-- Finite sets of strictly negative sites. -/
abbrev Past (V : Type*) [AddCommGroup V] [LinearOrder V] := {A : Finset V // ∀ a ∈ A, a < 0}

/-- Increment at the origin after a finite past. -/
def inc (E : Finset V → ℝ) (A : Past V) : ℝ := E (insert 0 A.1) - E A.1
def rateOf (E : Finset V → ℝ) : ℝ := ⨅ A : Past V, inc E A

omit [IsOrderedAddMonoid V] in
lemma Past.zero (A : Past V) : (0:V) ∉ A.1 := fun h => lt_irrefl _ (A.2 0 h)

instance : Nonempty (Past V) := ⟨⟨∅, by simp⟩⟩

lemma Sub.inc_nonneg (h : Sub E l) (A : Past V) : 0 ≤ inc E A :=
  sub_nonneg.mpr (h.mono _ _ A.zero)

lemma Sub.bdd (h : Sub E l) : BddBelow (Set.range (inc E)) :=
  ⟨0, by rintro _ ⟨A, rfl⟩; exact h.inc_nonneg A⟩

lemma Sub.inc_at (h : Sub E l) (a : V) (A : Past V) :
    E (insert a (slide a A.1)) - E (slide a A.1) = inc E A := by
  have := h.inv (insert 0 A.1) a
  rw [slide_insert, zero_add] at this
  rw [this, h.inv]; rfl

lemma Sub.lower (h : Sub E l) (F : Finset V) : #F * rateOf E ≤ E F := by
  induction F using Finset.induction_on_max with
  | empty => simp [h.empty]
  | insert a s hs ih =>
    have ha : a ∉ s := fun q => lt_irrefl _ (hs a q)
    let A : Past V := ⟨slide (-a) s, fun y hy => by
      have := hs _ (mem_slide.mp hy)
      rw [sub_neg_eq_add] at this
      exact (add_lt_iff_neg_right a).mp this⟩
    have e : slide a A.1 = s := by ext y; simp [A, mem_slide]
    have i := h.inc_at a A
    rw [e] at i
    have := ciInf_le h.bdd A
    rw [card_insert_of_notMem ha]
    push_cast
    unfold rateOf at ih ⊢
    linarith

lemma Sub.upper (h : Sub E l) (A : Past V) (F : Finset V) :
    E F ≤ ∑ x ∈ F, if slide x A.1 ⊆ F then inc E A else l := by
  induction F using Finset.induction_on_max with
  | empty => simp [h.empty]
  | insert a s hs ih =>
    have ha : a ∉ s := fun q => lt_irrefl _ (hs a q)
    have key (x : V) (hx : x ≤ a) : slide x A.1 ⊆ insert a s ↔ slide x A.1 ⊆ s := by
      refine subset_insert_iff_of_notMem fun q => ?_
      have := A.2 _ (mem_slide.mp q)
      exact absurd hx (not_le.mpr (sub_neg.mp this))
    rw [sum_insert ha]
    have r : ∑ x ∈ s, (if slide x A.1 ⊆ insert a s then inc E A else l) =
        ∑ x ∈ s, if slide x A.1 ⊆ s then inc E A else l :=
      sum_congr rfl fun x hx => by simp only [key x (hs x hx).le]
    rw [r]
    simp only [key a le_rfl]
    split_ifs with q
    · have := h.sub _ _ a q ha
      rw [h.inc_at] at this
      linarith
    · have := h.sub ∅ s a (empty_subset _) ha
      rw [h.empty, insert_empty_eq] at this
      linarith [h.one a]

/-- Existence of the rate, identified as the infimum of finite conditional increments. -/
theorem Sub.limit (h : Sub E l) (hl : 0 ≤ l) (F : ℕ → Finset V) (ne : ∀ n, (F n).Nonempty)
    (fol : ∀ u, Tendsto (fun n => (Set.ncard {x | x ∈ F n ∧ x + u ∉ F n} : ℝ) / #(F n)) atTop (𝓝 0)) :
    Tendsto (fun n => E (F n) / #(F n)) atTop (𝓝 (rateOf E)) := by
  have nc (n : ℕ) (u : V) :
      Set.ncard {x | x ∈ F n ∧ x + u ∉ F n} = #{x ∈ F n | x + u ∉ F n} := by
    rw [← Set.ncard_coe_finset, coe_filter]
  simp only [nc] at fol
  have pos (n : ℕ) : (0:ℝ) < #(F n) := by exact_mod_cast (ne n).card_pos
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A, hA⟩ := exists_lt_of_ciInf_lt (show rateOf E < rateOf E + ε / 2 by linarith)
  have ht : Tendsto (fun n => (∑ u ∈ A.1, (#{x ∈ F n | x + u ∉ F n} : ℝ) / #(F n)) * l)
      atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum A.1 fun u _ => fol u).mul_const l
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith))] with n hn
  have lo := h.lower (F n)
  have up := h.upper A (F n)
  have bad : (#{x ∈ F n | ¬slide x A.1 ⊆ F n} : ℝ) ≤ ∑ u ∈ A.1, (#{x ∈ F n | x + u ∉ F n} : ℝ) := by
    have : {x ∈ F n | ¬slide x A.1 ⊆ F n} ⊆ A.1.biUnion fun u => {x ∈ F n | x + u ∉ F n} := by
      intro x hx
      obtain ⟨hx, q⟩ := mem_filter.mp hx
      obtain ⟨y, hy, hy'⟩ := not_subset.mp q
      exact mem_biUnion.mpr ⟨y - x, mem_slide.mp hy, mem_filter.mpr ⟨hx, by simpa using hy'⟩⟩
    exact_mod_cast (card_le_card this).trans card_biUnion_le
  have good : (#{x ∈ F n | slide x A.1 ⊆ F n} : ℝ) ≤ #(F n) := by
    exact_mod_cast card_le_card (filter_subset _ _)
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at up
  have up' : E (F n) / #(F n) ≤ inc E A + (∑ u ∈ A.1, (#{x ∈ F n | x + u ∉ F n} : ℝ) / #(F n)) * l := by
    rw [← sum_div, div_le_iff₀ (pos n), add_mul, mul_right_comm, div_mul_cancel₀ _ (pos n).ne']
    have a := mul_le_mul_of_nonneg_right good (h.inc_nonneg A)
    have b := mul_le_mul_of_nonneg_right bad hl
    linarith
  have lo' : rateOf E ≤ E (F n) / #(F n) := (le_div_iff₀ (pos n)).mpr (by linarith)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Entropy
