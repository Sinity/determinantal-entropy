import LongRunVariance.Partition
import LongRunVariance.OneEdge
import LongRunVariance.Gaussian

noncomputable section
namespace LongRunVariance.Symbol
open Real Finset
variable {n : ℕ}

def displacement (v : Fin (n+1) → ℤ) (i : Fin (n+1)) :=
  (doubled (height v i) i : ℝ)/2

lemma displacement_eq (v : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    displacement v i = partialSums (fun j => step (v j)) i := by
  have eq : (Iic i).card = i.val+1 := Fin.card_Iic _
  simp only [displacement,doubled,height,partialSums,step,Int.cast_add,Int.cast_mul,
    Int.cast_ofNat,Int.cast_natCast,Int.cast_one,Int.cast_sum,sum_add_distrib,sum_const,
    nsmul_eq_mul,eq,Nat.cast_add,Nat.cast_one]
  ring

def edgeFactor (N L z h u : ℝ) :=
  exp (logEdge N L z (h+u) - logEdge N L z h)

def rawEdge (N L : ℝ) (i : ℤ) := 1 / cosh ((i:ℝ)/L) ^ N

lemma edge_decomposition (N L : ℝ) (s v : Fin (n+1) → ℤ) (j : Fin n) :
    rawEdge N L (forced s v j) = exp (logEdge N L (observed s j) 0) *
      edgeFactor N L (observed s j) 0 (displacement v j.castSucc) := by
  rw [edgeFactor,← exp_add,zero_add,show ∀ x y : ℝ, x + (y-x) = y by intros; ring]
  have eq : observed s j - displacement v j.castSucc = (forced s v j:ℝ) := by
    simp only [observed,displacement,doubled,forced,Int.cast_sub,Int.cast_add,Int.cast_mul,
      Int.cast_ofNat,Int.cast_natCast,Int.cast_one]
    ring
  rw [logEdge,eq,potential,rawEdge,rpow_def_of_pos (cosh_pos _),one_div,← exp_neg]
  congr 1
  ring

def emptyKernel (A : ℤ → ℝ) (N L : ℝ) (s : Fin (n+1) → ℤ) :=
  ∑' v : compatible s, (∏ i, A (v.val i)) *
    ∏ j : Fin n, edgeFactor N L (observed s j) 0 (displacement v.val j.castSucc)

theorem empty_identity (η : ℝ) (A b : ℤ → ℝ) (N L : ℝ) (s : Fin (n+1) → ℤ) :
    emptyWeight η A b (rawEdge N L) s = startWeight η N L s * emptyKernel A N L s := by
  rw [emptyWeight,emptyKernel,← tsum_mul_left]
  apply tsum_congr
  intro v
  simp only [expanded,component,Bool.false_eq_true,if_false,edge_decomposition,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin,startWeight]
  ring

#print axioms displacement_eq
#print axioms empty_identity
end LongRunVariance.Symbol
