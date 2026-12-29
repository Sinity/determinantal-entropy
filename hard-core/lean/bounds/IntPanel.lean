import IntPanelRays
import IntPanelAll

/-!
Integer certificates for the five-dimensional finite cone test.
Use `contains` on a table index or `containsP` on gap indices.
The separate matrix identities must identify the table with the desired
operators at those indices. The functional is the integer row `w`, and
`ray_e` identifies the last generator with the vector of ones.
-/

namespace HardCoreTransfer.IntPanel

/-- After multiplication by a positive integer, the image of generator i
is an integer combination of five rays. The coefficient on the ones
vector is positive and the other four coefficients are nonnegative. -/
def Combination (D : Fin 5 → Fin 5 → Int) (i : Fin 286) : Prop :=
  ∃ (d a b c s q : Int) (u v t z : Fin 286),
    0 < d ∧ 0 < a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ s ∧ 0 ≤ q ∧
    ∀ k : Fin 5,
      d * (D k 0 * ray i 0 + D k 1 * ray i 1 + D k 2 * ray i 2 + D k 3 * ray i 3 + D k 4 * ray i 4) =
        a * ray 285 k + (b * ray u k + (c * ray v k + (s * ray t k + q * ray z k)))

/-- All 29 × 286 integer conic containments, with no checking premise. -/
theorem contains (j : Nat) (hj : j < 29) (i : Fin 286) :
    Combination (matrix j) i := by
  let D := matrices.getD j D0
  have hm : D ∈ matrices := getD_mem (by rw [matrices_length]; exact hj) D0
  obtain ⟨d, a, b, c, s, q, u, v, t, z, hd, ha, hb, hc, hs, hq, h⟩ := covered D hm _ (gen_mem i)
  refine ⟨d, a, b, c, s, q, u, v, t, z, hd, ha, hb, hc, hs, hq, ?_⟩
  intro k
  have hk := h k
  rw [Mat.mul_get] at hk
  exact hk

/-- First block, indexed by n in Q X^n U. -/
theorem containsP (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 29) (i : Fin 286) :
    Combination (matrix (n - 1)) i :=
  contains _ (by omega) i

end HardCoreTransfer.IntPanel
