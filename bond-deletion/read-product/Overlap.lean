import ReadProduct.Copies
import Mathlib.Tactic.NormNum

/-!
# An overlapping family with varying weights

Use two coins. For each of the four subsets, record whether all its coins
are true. This tests empty reads, both singletons and a two-block read.
Each block has budget exactly one, while total weight exceeds one.
-/

noncomputable section
namespace ReadChecks
open Finset ReadProduct

def observed (x : Bool → Bool) : Finset (Finset Bool) :=
  univ.filter fun s => ∀ b ∈ s, x b = true

def weight (s : Finset Bool) : ℝ := if s = univ then 1 / 3 else 2 / 3

theorem observed_mono : Monotone observed := by
  intro x y h s hs
  refine mem_filter.mpr ⟨mem_univ _, fun b hb => ?_⟩
  have he := (mem_filter.mp hs).2 b hb
  have hxy := h b
  rw [he] at hxy
  exact le_antisymm (by cases y b <;> decide) hxy

theorem observed_reads (s : Finset Bool) (x y : Bool → Bool)
    (h : ∀ b ∈ s, x b = y b) : s ∈ observed x ↔ s ∈ observed y := by
  simp only [observed, mem_filter, mem_univ, true_and]
  exact ⟨fun hx b hb => (h b hb).symm.trans (hx b hb),
    fun hy b hb => (h b hb).trans (hy b hb)⟩

theorem local_weight (b : Bool) : ∑ s ∈ univ.filter (fun s : Finset Bool => b ∈ s), weight s = 1 := by
  have he : univ.filter (fun s : Finset Bool => b ∈ s) = {{b}, univ} := by
    revert b
    decide
  have h : ({b} : Finset Bool) ≠ univ := by revert b; decide
  rw [he, sum_insert (by simpa only [mem_singleton] using h), sum_singleton]
  simp only [weight, ite_eq_right h, ite_true]
  norm_num

theorem total_weight : 1 < ∑ s, weight s := by
  have he : (univ : Finset (Finset Bool)) = {∅, {true}, {false}, univ} := by decide
  rw [he, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  have ht : ({true} : Finset Bool) ≠ univ := by decide
  have hf : ({false} : Finset Bool) ≠ univ := by decide
  have he' : (∅ : Finset Bool) ≠ univ := by decide
  simp only [weight, ite_eq_right ht, ite_eq_right hf, ite_eq_right he', ite_true]
  norm_num

theorem observed_marginal (a : Bool → ℝ) (s : Finset Bool) :
    (∑ x : Bool → Bool, (∏ b, coin (a b) (x b)) *
      (if s ∈ observed x then 1 else 0)) = ∏ b ∈ s, a b := by
  let g (b t : Bool) := coin (a b) t * (if b ∈ s → t = true then 1 else 0)
  calc
    _ = ∑ x : Bool → Bool, ∏ b, g b (x b) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [g, prod_mul_distrib, Fintype.prod_boole, observed, mem_filter, mem_univ, true_and]
      congr 1
      simp
    _ = ∏ b, ∑ t, g b t := (Fintype.prod_sum g).symm
    _ = ∏ b, if b ∈ s then a b else 1 := by
      refine prod_congr rfl fun b _ => ?_
      by_cases h : b ∈ s <;> simp [h, g, coin]
    _ = _ := by
      rw [← prod_filter, show univ.filter (fun b => b ∈ s) = s by ext; simp]

end ReadChecks
