import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# A single event copied to every reader

The finite model and intersection test in the sharpness argument for (D).
-/

noncomputable section
namespace ReadProduct
open Finset

/-- Bernoulli mass on the two-point chain. -/
def coin (a : ℝ) (t : Bool) : ℝ := if t then a else 1 - a

theorem coin_associated {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (u v : Bool → ℝ) (hu : Monotone u) (hv : Monotone v) :
    (∑ t, coin a t * u t) * (∑ t, coin a t * v t) ≤ ∑ t, coin a t * (u t * v t) := by
  have he : false ≤ true := by decide
  have hn := mul_nonneg (sub_nonneg.mpr (hu he)) (sub_nonneg.mpr (hv he))
  simp only [Fintype.sum_bool, coin, Bool.false_eq_true, ite_false, ite_true]
  apply sub_nonneg.mp
  convert mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha')) hn using 1
  ring

variable {ι : Type} [Fintype ι]

/-- Every event sees the same single block. -/
def copies (ι : Type) [Fintype ι] (x : Unit → Bool) : Finset ι :=
  if x () then univ else ∅

private theorem sum_one_block (g : Bool → ℝ) :
    (∑ x : Unit → Bool, g (x ())) = g true + g false := by
  rw [← Fintype.sum_bool g]
  exact Fintype.sum_equiv (Equiv.funUnique Unit Bool) _ _ (fun _ => rfl)

/-- The one-block input meets the probabilistic and read hypotheses, with
each event of probability `a`. In particular the reader count is exact. -/
theorem copies_model (ι : Type) [Fintype ι] [DecidableEq ι] {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    let p : Unit → Bool → ℝ := fun _ => coin a
    let q : (Unit → Bool) → ℝ := fun x => coin a (x ())
    let reads : ι → Finset Unit := fun _ => univ
    (∀ b t, 0 ≤ p b t) ∧ (∀ b, ∑ t, p b t = 1) ∧
    (∀ b, ∀ u v : Bool → ℝ, Monotone u → Monotone v →
      (∑ t, p b t * u t) * (∑ t, p b t * v t) ≤ ∑ t, p b t * (u t * v t)) ∧
    (∀ x, q x = ∏ b, p b (x b)) ∧ Monotone (copies ι) ∧
    (∀ i (x y : Unit → Bool), (∀ b ∈ reads i, x b = y b) →
      (i ∈ copies ι x ↔ i ∈ copies ι y)) ∧
    (∀ b, (univ.filter (fun i => b ∈ reads i)).card = Fintype.card ι) ∧
    (∀ i, (∑ x, q x * (if i ∈ copies ι x then 1 else 0)) = a) := by
  refine ⟨?_, ?_, fun _ => coin_associated ha ha', ?_, ?_, ?_, ?_, ?_⟩
  · intro _ t
    cases t
    · exact sub_nonneg.mpr ha'
    · exact ha
  · intro _
    simp [coin]
  · intro x
    simp
  · intro x y h
    have hxy := h ()
    unfold copies
    cases hx : x () <;> cases hy : y () <;> simp
    rw [hx, hy] at hxy
    exact ((by decide : ¬ true ≤ false) hxy).elim
  · intro i x y h
    rw [show x = y from funext fun b => h b (mem_univ b)]
  · intro b
    simp
  · intro i
    change (∑ x : Unit → Bool, coin a (x ()) *
      (if i ∈ (if x () then (univ : Finset ι) else ∅) then 1 else 0)) = a
    rw [sum_one_block (fun t => coin a t *
      (if i ∈ (if t then (univ : Finset ι) else ∅) then 1 else 0))]
    simp [coin]

variable [DecidableEq ι]

/-- The increasing test of simultaneous occurrence. -/
def allTrue (t : Finset ι) : ℝ := if t = univ then 1 else 0

theorem monotone_allTrue : Monotone (allTrue (ι := ι)) := by
  intro s t h
  by_cases hs : s = univ
  · subst s
    rw [show t = univ from Subset.antisymm (subset_univ t) h]
  · simp only [allTrue, ite_eq_right hs]
    split
    · exact zero_le_one
    · exact le_rfl

/-- The intersection has probability `a` for copies and the product of the
biases for independent bits. -/
theorem copies_intersection [Nonempty ι] (a : ℝ) (bias : ι → ℝ) :
    (∑ x : Unit → Bool, coin a (x ()) * allTrue (copies ι x)) = a ∧
    (∑ t : Finset ι, (∏ i, if i ∈ t then bias i else 1 - bias i) * allTrue t) =
      ∏ i, bias i := by
  constructor
  · unfold copies
    rw [sum_one_block (fun t => coin a t * allTrue (if t then (univ : Finset ι) else ∅))]
    simp [coin, allTrue, Ne.symm (univ_nonempty (α := ι)).ne_empty]
  · simp [allTrue]

end ReadProduct
