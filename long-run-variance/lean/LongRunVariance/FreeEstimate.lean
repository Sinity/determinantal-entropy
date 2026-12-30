import LongRunVariance.FreeEnd
import LongRunVariance.ShiftBound
import LongRunVariance.Exceptional

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real MeasureTheory Finset
open scoped NNReal
variable {m : ℕ}

lemma product_near {C ε : ℝ} (hc : 1 ≤ C) (he : 0 ≤ ε) (f : Fin m → ℂ)
    (bound : ∀ i, ‖f i‖ ≤ C) (small : ∀ i, ‖f i - 1‖ ≤ ε) :
    ‖∏ i, f i - 1‖ ≤ m*ε*C^m := by
  have cp : 0 ≤ C := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (fun i => f i.succ) (fun _ => bound _) (fun _ => small _)
    let P := ∏ i : Fin m, f i.succ
    rw [Fin.prod_univ_succ,Nat.cast_succ,pow_succ]
    have g : ‖f 0*(P-1)‖ ≤ C*(m*ε*C^m) := by
      rw [norm_mul]
      exact mul_le_mul (bound _) h (norm_nonneg _) cp
    rw [show f 0*(∏ i : Fin m, f i.succ)-1 = f 0*(P-1)+(f 0-1) by unfold P; ring]
    apply (norm_add_le _ _).trans
    apply (add_le_add g (small _)).trans
    linarith [le_mul_of_one_le_right he (one_le_pow₀ hc (n := m+1)),pow_succ C m,
      congrArg (fun z => ε*z) (pow_succ C m)]

def closeStep (R ε : ℝ) (l : Layer) :=
  ∀ u : ℝ, |u| ≤ 1/R → ‖(∑' k, l.kernel k * phase (u*((k:ℝ)/2))) - 1‖ ≤ ε

lemma free_factor_bound {C : ℝ} (l : Layer) (h : ∀ t, ‖series l.kernel t‖ ≤ C) (u : ℝ) :
    ‖∑' k, l.kernel k * phase (u*((k:ℝ)/2))‖ ≤ C := by
  have g := shift_series l u 0
  rw [eval_series (shift l u).finite] at g
  simp only [AddCircle.fourier_eval_zero,smul_eq_mul,mul_one,shift] at g
  rw [g]
  exact h _

lemma free_continuous (ls : Fin m → Layer) : Continuous (freeSymbol ls) := by
  have e : freeSymbol ls = fun ξ => ∑' v,
      walk (fun i => bare (ls i)) v * phase (argument v ξ) := funext (free_sum ls)
  rw [e]
  refine continuous_tsum ?_ (walk_sum (fun i => bare (ls i))).norm ?_
  · intro v
    unfold phase argument
    fun_prop
  · intro v ξ
    simp [norm_mul,phase_norm]

#print axioms product_near
end
end LongRunVariance.Symbol.Propagation
