import ReadProduct.Copies
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Necessity of the reader budget

Use the single block in `copies_model` and the increasing intersection test
`allTrue`. The two sides below are written in the opposite order from (D).
-/

namespace ReadProduct
open Finset

/-- If the budget on one block is exceeded, letting every reader copy that
block gives a strict failure of domination for every interior parameter. -/
theorem copies_violate {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (w : ι → ℝ) (hw : 1 < ∑ i, w i) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (∑ t : Finset ι, (∏ i, if i ∈ t then a ^ w i else 1 - a ^ w i) * allTrue t) <
      ∑ x : Unit → Bool, coin a (x ()) * allTrue (copies ι x) := by
  obtain ⟨hl, hr⟩ := copies_intersection a (fun i => a ^ w i)
  rw [hl, hr, ← Real.rpow_sum_of_pos ha]
  exact (Real.rpow_lt_rpow_of_exponent_gt ha ha' hw).trans_eq (Real.rpow_one a)

/-- For `k` copies every common exponent above `1/k` fails. -/
theorem read_k_sharp (k : ℕ) (hk : 0 < k) {r : ℝ} (hr : 1 / (k : ℝ) < r)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (∑ t : Finset (Fin k), (∏ i : Fin k, if i ∈ t then a ^ r else 1 - a ^ r) * allTrue t) <
      ∑ x : Unit → Bool, coin a (x ()) * allTrue (copies (Fin k) x) := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine copies_violate (fun _ : Fin k => r) ?_ ha ha'
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  exact (div_lt_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mp hr

end ReadProduct
