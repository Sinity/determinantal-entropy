import LongRunVariance.Quadratic

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped NNReal
variable {m : ℕ}

def varianceAt (N L : ℝ) (x : Arrival) :=
  if x.terminal then 0 else N*curve ((x.z-x.start)/L)/L^2

lemma variance_range {N L : ℝ} (hn : 0 ≤ N) (x : Arrival) :
    0 ≤ varianceAt N L x ∧ varianceAt N L x ≤ N/L^2 := by
  unfold varianceAt
  split
  · exact ⟨le_rfl,by positivity⟩
  · exact ⟨div_nonneg (mul_nonneg hn (curve_range _).1) (sq_nonneg _),
      div_le_div_of_nonneg_right (mul_le_of_le_one_right hn (curve_range _).2) (sq_nonneg _)⟩

def profile {N : ℝ} (hn : 0 ≤ N) (L : ℝ) (x : Fin m → Arrival) (i : Fin m) : ℝ≥0 :=
  ⟨varianceAt N L (x i),(variance_range hn _).1⟩

lemma profile_total {N L : ℝ} (hn : 0 ≤ N) (x : Fin m → Arrival) :
    (∑ i, (profile hn L x i:ℝ)) ≤ m*N/L^2 := by
  apply (sum_le_sum (s := univ) (fun i _ => (variance_range (L := L) hn (x i)).2)).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma profile_diag {N : ℝ} (hn : 0 ≤ N) (L : ℝ) (x : Fin m → Arrival) (i : Fin m) (k : ℤ) :
    (x i).weight N L true k = exp (-(profile hn L x i:ℝ)*((k:ℝ)/2)^2/2) := by
  change (x i).weight N L true k = exp (-varianceAt N L (x i)*((k:ℝ)/2)^2/2)
  simp only [Arrival.weight,varianceAt,ite_true]
  split
  · simp
  · rw [gaussianEdge]
    congr 1
    ring

#print axioms profile_total
#print axioms profile_diag
end
end LongRunVariance.Symbol.Propagation
