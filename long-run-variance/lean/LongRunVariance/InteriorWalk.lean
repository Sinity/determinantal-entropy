import LongRunVariance.Interior

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {m : ℕ} {R N C : ℝ} {A : ℤ → ℝ}

theorem interior_walk (hr : 0 < R) (hn : 0 ≤ N) (strip : Strip (onOdd A) R C)
    (L h : ℝ) (z : Fin m → ℝ) (v : Fin m → ℤ)
    (b : ∀ i, |tilt (scores N L h z) i| ≤ 1/(4*R)) :
    walk (fun i => layer hr hn strip L false (interior N L h z b i)) (oddSteps v) =
      (interiorTerm A N L h z v:ℂ) := by
  have e (i) : onOdd A (oddSteps v i) = (A (v i):ℂ) := odd_eq _ _
  have g (i) : (interior N L h z b i).tilt = tilt (scores N L h z) i := rfl
  simp only [walk,layer,twist,e,g,interior_diag,prod_mul_distrib,← Complex.ofReal_prod,
    ← Complex.ofReal_mul,interior_tilt,← Real.exp_sum,sum_neg_distrib,interiorTerm]
  congr 1
  rw [exp_neg]
  field_simp

lemma oddSteps_inj : Function.Injective (oddSteps (m := m)) := by
  intro v w h
  funext i
  have e := congrFun h i
  unfold oddSteps embedOdd at e
  omega

lemma interior_support (hr : 0 < R) (hn : 0 ≤ N) (strip : Strip (onOdd A) R C)
    (L : ℝ) (x : Fin m → Controlled R) {v : Fin m → ℤ}
    (h : walk (fun i => layer hr hn strip L false (x i)) v ≠ 0) :
    v ∈ Set.range oddSteps := by
  refine ⟨fun i => v i/2,?_⟩
  funext i
  by_contra e
  apply h
  unfold walk
  apply prod_eq_zero (mem_univ i)
  change embedOdd (v i/2) ≠ v i at e
  simp [layer,twist,onOdd,e]

#print axioms interior_walk
#print axioms interior_support
end
end LongRunVariance.Symbol.Propagation
