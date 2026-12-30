import LongRunVariance.LossTravel

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L T D η : ℝ} {s : Fin (n+1) → ℤ} {A : ℤ → ℝ}

def emptyBase (p : EmptyIndex R N L s) :=
  (p.val.val.map (SideClass.logAt N L (padData (observed s)))).sum

lemma empty_product (η T : ℝ) (v : Fin (n+1) → ℤ) :
    broadProduct η T (emptySource n).1 v = (1-η)^(n+1) := by
  simp [broadProduct,component,emptySource]

theorem empty_bound (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (strip : Strip (onOdd A) R (exp D)) (hu : η < 1) (T : ℝ)
    (p : EmptyIndex R N L s) :
    |emptyValue hr hn hl le A η s p| ≤
      broadProduct η T (emptySource n).1 (fun _ => 0) *
        exp (emptyBase p + ((n+1:ℝ)*D+1/2) - groupTravel (emptyCode hr p)/(2*R)) := by
  have b := pieces_controlled (z := padData (observed s)) hr hn hl le p.val.property
  have e : (∑ i, (readSegment b i).startLog) = emptyBase p :=
    SideClass.sum_get p.val.val (SideClass.logAt N L (padData (observed s)))
  have a := cut_bound hr hn (exp_pos _).le strip p.val.property b
  rw [e,← exp_nat_mul,← exp_add,← exp_add] at a
  have nonneg := pow_nonneg (sub_nonneg.mpr hu.le) (n+1)
  rw [emptyValue,abs_mul,abs_of_nonneg nonneg,empty_product,empty_travel]
  apply mul_le_mul_of_nonneg_left _ nonneg
  apply a.trans
  rw [exp_le_exp,Nat.cast_add,Nat.cast_one,neg_div]
  linarith

#print axioms empty_bound
end
end LongRunVariance.Symbol.Propagation
