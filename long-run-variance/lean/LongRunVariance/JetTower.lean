import LongRunVariance.LogUniform
import LongRunVariance.JetIncrement

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real

lemma tower_smooth {m : ℕ} (u : ℕ → ℝ → ℂ)
    (d : ∀ i ≤ m, ∀ x, HasDerivAt (u i) (u (i+1) x) x) :
    ContDiff ℝ m (u 0) ∧ ∀ i ≤ m, iteratedDeriv i (u 0) = u i := by
  have e (i : ℕ) (hi : i ≤ m) : iteratedDeriv i (u 0) = u i := by
    induction i with
    | zero => rw [iteratedDeriv_zero]
    | succ i ih =>
      rw [iteratedDeriv_succ,ih (by omega)]
      exact funext fun x => (d i (by omega) x).deriv
  refine ⟨contDiff_nat_iff_iteratedDeriv.mpr ⟨?_,?_⟩,e⟩
  · intro i hi
    rw [e i hi]
    exact continuous_iff_continuousAt.mpr fun x => (d i hi x).continuousAt
  · intro i hi
    rw [e i hi.le]
    exact fun x => (d i hi.le x).differentiableAt

lemma complex_tower {f : ℝ → ℝ} (h : ContDiff ℝ 46 f) :
    ContDiff ℝ 42 (fun x => (f x:ℂ)) ∧ ∀ i ≤ 42,
      iteratedDeriv i (fun x => (f x:ℂ)) = fun x => Complex.ofReal (iteratedDeriv i f x) := by
  have g (i : ℕ) (hi : i ≤ 42) (x : ℝ) :
      HasDerivAt (fun y => Complex.ofReal (iteratedDeriv i f y)) (Complex.ofReal (iteratedDeriv (i+1) f x)) x := by
    rw [iteratedDeriv_succ]
    exact (((contDiff_nat_iff_iteratedDeriv (n := 46)).mp h).2 i (by omega) x).hasDerivAt.ofReal_comp
  simpa only [iteratedDeriv_zero] using!
    tower_smooth (m := 42) (fun i y => Complex.ofReal (iteratedDeriv i f y)) g

lemma smooth_tower {R : ℝ} (p : 0 < R) (z : ℂ) :
    ContDiff ℝ 42 (logSmooth R z 0) ∧
      ∀ i ≤ 42, iteratedDeriv i (logSmooth R z 0) = logSmooth R z i :=
  tower_smooth (m := 42) (logSmooth R z) fun _ hi x => logSmooth_deriv p (by omega) z x

#print axioms complex_tower
#print axioms smooth_tower
end
end LongRunVariance.Symbol.Propagation
