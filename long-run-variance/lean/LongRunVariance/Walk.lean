import LongRunVariance.Difference
import LongRunVariance.Products
import LongRunVariance.Prefix

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Finset
variable {m : ℕ}

def walk (ls : Fin m → Layer) (v : Fin m → ℤ) :=
  ∏ i, (ls i).kernel (v i) * (ls i).diagonal (partialSums v i)

def toEnd (ls : Fin m → Layer) (j : ℤ) (v : Fin m → ℤ) :=
  if ∑ i, v i = j then walk ls v else 0

lemma walk_sum (ls : Fin m → Layer) : Summable (walk ls) := by
  have h := tensor_sum (fun i => (ls i).kernel) (fun i => ∑' x, (ls i).kernel x)
    (fun i => (ls i).finite.hasSum)
  apply Summable.of_norm_bounded h.summable.norm
  intro v
  rw [walk,norm_prod,norm_prod]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) ((ls i).contract _)

lemma endpoint_sum (ls : Fin m → Layer) (j : ℤ) : Summable (toEnd ls j) := by
  apply Summable.of_norm_bounded (walk_sum ls).norm
  intro v
  unfold toEnd
  split
  · exact le_rfl
  · simp

lemma walk_snoc (ls : Fin (m+1) → Layer) (v : Fin m → ℤ) (i j : ℤ) :
    toEnd ls j (Fin.snoc v i) =
      (ls (Fin.last m)).diagonal j * (ls (Fin.last m)).kernel i *
        toEnd (fun k => ls k.castSucc) (j-i) v := by
  have eq : ∑ k : Fin (m+1), (Fin.snoc v i : Fin (m+1) → ℤ) k = (∑ k, v k)+i := by
    rw [Fin.sum_univ_castSucc]
    simp
  unfold toEnd
  rw [eq]
  by_cases e : (∑ k, v k) = j-i
  · have g : (∑ k, v k)+i = j := by omega
    rw [if_pos g,if_pos e,walk,Fin.prod_univ_castSucc,walk]
    have last : partialSums (Fin.snoc v i : Fin (m+1) → ℤ) (Fin.last m) = j := by
      rw [partialSums,show Iic (Fin.last m) = univ by ext; simp [Fin.le_last],eq,g]
    have pre (k : Fin m) : partialSums (Fin.snoc v i : Fin (m+1) → ℤ) k.castSucc =
        partialSums v k := by
      rw [partialSums,Fin.sum_Iic_castSucc]
      simp [partialSums]
    simp only [pre,last,Fin.snoc_castSucc,Fin.snoc_last]
    ring
  · rw [if_neg (by omega : (∑ k, v k)+i ≠ j),if_neg e,mul_zero]

#print axioms walk_snoc
end
end LongRunVariance.Symbol.Propagation
