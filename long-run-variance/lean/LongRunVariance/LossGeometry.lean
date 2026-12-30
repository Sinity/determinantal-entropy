import LongRunVariance.LossBound
import LongRunVariance.LossMain
import LongRunVariance.Assigned

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L T D η : ℝ} {s : Fin (n+1) → ℤ} {A : ℤ → ℝ}

def Geometry (hr : 0 < R) (T : ℝ) (s : Fin (n+1) → ℤ) (N L : ℝ) :=
  ∀ x : LossIndex R N L s, ∃ a : Assignment (lossCode hr x),
    (∑ i, changeLength (lossCode hr x).src a.label (lossRise x)
      (rise a.label.1.val s a.label.2) i) ≤
      groupTravel (lossCode hr x) + 2*(allDeltas (lossCode hr x).cuts).length*(T+1) ∧
    900*totalActive (lossCode hr x).cuts*N ≤
      Symbol.likelihood N L s a.label - lossBase x

theorem bad_of_geometry (hr : 0 < R) (hn : 1 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (hd : 0 ≤ D) (strip : Strip (onOdd A) R (exp D)) (ht : 1 ≤ T)
    (fam : FamilyBound (n+1) T L hr (by linarith : 0 ≤ N) strip)
    (ha : Summable A) (sa : ∀ i, A (-i-1) = A i) (he : 0 < η) (hu : η < 1)
    (t : 2 ≤ n+1) (neq : N = log (n+1:ℝ)) (req : R = 100*N) (tr : 6*R ≤ T)
    (budget : (n+1:ℝ)*D+1/2 ≤ N) (price : log (T/(η*smallC)) ≤ 20*N)
    (geo : Geometry hr T s N L) : BadActual A η R T N L s := by
  subst R
  subst N
  have np : 0 ≤ log (n+1:ℝ) := by linarith
  apply bad_of_charge hr np hl le (exp_pos _).le ha strip ht sa he hu t
  obtain ⟨_,_,_,pos,_⟩ := comparison_sum he hu ht np L s
  unfold Geometry at geo
  choose a length gain using geo
  refine assigned_charge (by positivity) (lossCode hr) (loss_inj hr) a hn ht tr _
    (fun i => (pos i).le) _ ?_
  intro x
  apply price_from_gain he hu ht s L (lossCode hr x) (a x).label
    (insert_preserves _ _ (a x).nonempty _) (lossRise x) le_rfl price (length x) (gain x)
  apply (loss_bound hr np hl le hd strip ht fam he hu x).trans
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => (component_positive he hu ht _ _).le)
  apply exp_le_exp.mpr
  exact sub_le_sub (add_le_add le_rfl (budget.trans
    (le_mul_of_one_le_left np (by simp)))) le_rfl

#print axioms bad_of_geometry
end
end LongRunVariance.Symbol.Propagation
