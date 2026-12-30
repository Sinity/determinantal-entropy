import LongRunVariance.GroupCharge
import LongRunVariance.CompareJumps
import LongRunVariance.EmptyBaseline

namespace LongRunVariance.Symbol
noncomputable section
open Real Finset
variable {n : ℕ} {τ : ℝ} {select : Source n → List Run}

def likelihood (N L : ℝ) (s : Fin (n+1) → ℤ) (y : Label n) :=
  ∑ j : Fin n, logEdge N L (observed s j) ((plateau y.1.val s y.2 j.castSucc:ℝ)/2)

set_option maxHeartbeats 800000 in
lemma comparison_eq (η T N L : ℝ) (s : Fin (n+1) → ℤ) (y : Label n) :
    comparison η T N L s y =
      broadProduct η T y.1.val (rise y.1.val s y.2) * exp (likelihood N L s y) := by
  rw [comparison,baseline,broadProduct,likelihood,exp_sum]
  apply congrArg (fun z : ℝ => (∏ i, component η (fun _ => 1) (halfBroad T) (y.1.val i) (rise y.1.val s y.2 i))*z)
  refine prod_congr rfl fun j _ => ?_
  simp only [halfEdge,logEdge,observed,Int.cast_sub,sub_div,sub_zero]

theorem price_from_gain {η T A D f : ℝ} (he : 0 < η) (hu : η < 1) (ht : 1 ≤ T)
    (s : Fin (n+1) → ℤ) (L : ℝ) (x : CutGroup τ n select) (y : Label n)
    (p : Preserves x.src y) (v : Fin (n+1) → ℤ)
    (a : A ≤ log (n+1:ℝ)) (b : log (T/(η*smallC)) ≤ 20*log (n+1:ℝ))
    (length : (∑ i, changeLength x.src y v (rise y.1.val s y.2) i) ≤
      groupTravel x + 2*(allDeltas x.cuts).length*(T+1))
    (gain : 900*totalActive x.cuts*log (n+1:ℝ) ≤ likelihood (log (n+1:ℝ)) L s y - D)
    (group : |f| ≤ broadProduct η T x.src.1 v * exp (D +
      ((allDeltas x.cuts).length+1:ℝ)*A - groupTravel x/(2*(100*log (n+1:ℝ))))) :
    priced T x y (comparison η T (log (n+1:ℝ)) L s y) f := by
  refine ⟨A,_,a,b,?_⟩
  rw [comparison_eq]
  have g := compare_jumps he hu ht x.src y p v (rise y.1.val s y.2)
  apply group.trans
  apply (mul_le_mul_of_nonneg_right g (exp_pos _).le).trans
  rw [mul_assoc (broadProduct _ _ _ _),mul_assoc (broadProduct _ _ _ _),← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => (component_positive he hu ht _ _).le)
  exact exp_le_exp.mpr (by linarith [div_le_div_of_nonneg_right length (by linarith : 0 ≤ T)])

#print axioms price_from_gain
end
end LongRunVariance.Symbol
