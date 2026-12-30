import LongRunVariance.PathTilt

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ}

lemma path_factors (N L : ℝ) (s : Fin (n+1) → ℤ) (v : compatible s) :
    (∏ i, factor (pathArrival N L s i).tilt (embedWalk s v i)) =
      exp (∑ i, pathScore N L s i * displacement v.val i) := by
  unfold factor
  rw [← Real.exp_sum]
  simp_rw [displacement_eq,tilt_identity]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [pathArrival,embedWalk,embedOdd,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    Int.cast_one,step]
  ring

def pathLayers {R N C : ℝ} {A : ℤ → ℝ} (hr : 0 < R) (hn : 0 ≤ N)
    (strip : Strip (onOdd A) R C) (L : ℝ) (s : Fin (n+1) → ℤ)
    (h : ∀ i, |tilt (pathScore N L s) i| ≤ 1/(4*R)) (g : Bool) (i : Fin (n+1)) :=
  layer hr hn strip L g ⟨pathArrival N L s i,h i⟩

variable {R N C : ℝ} {A : ℤ → ℝ}

theorem tilted_path (hr : 0 < R) (hn : 0 ≤ N) (strip : Strip (onOdd A) R C)
    (L : ℝ) (s : Fin (n+1) → ℤ) (h : ∀ i, |tilt (pathScore N L s) i| ≤ 1/(4*R))
    (v : compatible s) :
    walk (pathLayers hr hn strip L s h false) (embedWalk s v) =
      ((∏ i, A (v.val i)) *
        ∏ j : Fin n, edgeFactor N L (observed s j) 0 (displacement v.val j.castSucc) : ℝ) := by
  have e (i) : onOdd A (embedWalk s v i) = (A (v.val i):ℂ) := odd_eq _ _
  simp only [walk,pathLayers,layer,twist,e,prod_mul_distrib,← Complex.ofReal_prod,
    ← Complex.ofReal_mul,path_factors,path_diagonals]
  congr 1
  rw [exp_neg]
  field_simp

theorem empty_propagation (hr : 0 < R) (hn : 0 ≤ N) (strip : Strip (onOdd A) R C)
    (L : ℝ) (s : Fin (n+1) → ℤ) (h : ∀ i, |tilt (pathScore N L s) i| ≤ 1/(4*R)) :
    propagate (pointMass 0) (List.ofFn (pathLayers hr hn strip L s h false)) (ending s) =
      (emptyKernel A N L s:ℂ) := by
  rw [odd_walk _ s,emptyKernel,Complex.ofReal_tsum]
  · exact tsum_congr fun v => tilted_path hr hn strip L s h v
  · intro i j hj
    by_contra e
    apply hj
    simp [pathLayers,layer,twist,onOdd,e]

#print axioms empty_propagation
end
end LongRunVariance.Symbol.Propagation
