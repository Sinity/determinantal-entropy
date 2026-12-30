import LongRunVariance.PathTilt

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {m : ℕ} {R N C : ℝ} {A : ℤ → ℝ}

def oddSteps (v : Fin m → ℤ) := fun i => embedOdd (v i)
def heightDelta (v : Fin m → ℤ) := partialSums (fun i => step (v i))

def scores (N L h : ℝ) (z : Fin m → ℝ) := fun i => edgeScore N L (z i) h

def interior (N L h : ℝ) (z : Fin m → ℝ)
    (b : ∀ i, |tilt (scores N L h z) i| ≤ 1/(4*R)) (i : Fin m) : Controlled R :=
  ⟨⟨z i,h,tilt (scores N L h z) i,false⟩,b i⟩

def interiorTerm (A : ℤ → ℝ) (N L h : ℝ) (z : Fin m → ℝ) (v : Fin m → ℤ) :=
  (∏ i, A (v i)) * ∏ i, edgeFactor N L (z i) h (heightDelta v i)

lemma odd_prefix (v : Fin m → ℤ) (i : Fin m) :
    ((partialSums (oddSteps v) i:ℤ):ℝ)/2 = heightDelta v i := by
  rw [heightDelta,partialSums,partialSums,Int.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [oddSteps,embedOdd,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,step]
  ring

lemma interior_tilt (θ : Fin m → ℝ) (v : Fin m → ℤ) :
    (∏ i, factor (tilt θ i) (oddSteps v i)) = exp (∑ i, θ i*heightDelta v i) := by
  unfold factor heightDelta
  rw [← Real.exp_sum,tilt_identity]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [oddSteps,embedOdd,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,step]
  ring

lemma interior_diag (L h : ℝ) (z : Fin m → ℝ) (v : Fin m → ℤ)
    (b : ∀ i, |tilt (scores N L h z) i| ≤ 1/(4*R)) (i : Fin m) :
    (interior N L h z b i).weight N L false (partialSums (oddSteps v) i) =
      edgeFactor N L (z i) h (heightDelta v i) * exp (-(scores N L h z i*heightDelta v i)) := by
  simp only [interior,Arrival.weight,Bool.false_eq_true,ite_false,odd_prefix,
    scores,edgeFactor,residualEdge,← exp_add,sub_eq_add_neg]

#print axioms interior_tilt
end
end LongRunVariance.Symbol.Propagation
