import LongRunVariance.OddWalk
import LongRunVariance.Quadratic

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ}

def pathScore (N L : ℝ) (s : Fin (n+1) → ℤ) : Fin (n+1) → ℝ :=
  Fin.lastCases 0 (fun j => edgeScore N L (observed s j) 0)

def pathArrival (N L : ℝ) (s : Fin (n+1) → ℤ) (i : Fin (n+1)) : Arrival :=
  ⟨(doubled (s i) i:ℝ)/2,0,tilt (pathScore N L s) i,decide (i = Fin.last n)⟩

lemma embed_prefix (s : Fin (n+1) → ℤ) (v : compatible s) (i : Fin (n+1)) :
    ((partialSums (embedWalk s v) i:ℤ):ℝ)/2 = displacement v.val i := by
  rw [displacement_eq,partialSums,partialSums,Int.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [embedWalk,embedOdd,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,step]
  ring

lemma path_diagonal (N L : ℝ) (s : Fin (n+1) → ℤ) (v : compatible s) (j : Fin n) :
    (pathArrival N L s j.castSucc).weight N L false (partialSums (embedWalk s v) j.castSucc) =
    edgeFactor N L (observed s j) 0 (displacement v.val j.castSucc) *
      exp (-(pathScore N L s j.castSucc * displacement v.val j.castSucc)) := by
  simp only [pathArrival,Arrival.weight,decide_eq_true_eq,Fin.castSucc_ne_last,ite_false,
    Bool.false_eq_true,embed_prefix,pathScore,Fin.lastCases_castSucc,edgeFactor,residualEdge,
    observed,← exp_add,sub_eq_add_neg]

lemma path_diagonals (N L : ℝ) (s : Fin (n+1) → ℤ) (v : compatible s) :
    (∏ i, (pathArrival N L s i).weight N L false (partialSums (embedWalk s v) i)) =
    (∏ j : Fin n, edgeFactor N L (observed s j) 0 (displacement v.val j.castSucc)) *
      exp (-(∑ i, pathScore N L s i * displacement v.val i)) := by
  rw [Fin.prod_univ_castSucc,Fin.sum_univ_castSucc]
  simp_rw [path_diagonal]
  rw [prod_mul_distrib,← Real.exp_sum,sum_neg_distrib]
  simp [pathScore,pathArrival,Arrival.weight]

#print axioms path_diagonals
end
end LongRunVariance.Symbol.Propagation
