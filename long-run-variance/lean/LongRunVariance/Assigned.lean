import LongRunVariance.GroupPrice
import LongRunVariance.Round

namespace LongRunVariance.Symbol
noncomputable section
open Real Finset
variable {τ : ℝ} {n : ℕ} {select : Source n → List Run}

/-- The slots in I include one insertion per piece and possibly a terminal
closure. At old nonterminal jumps insertImage ignores the proposed level. -/
structure Assignment (x : CutGroup τ n select) where
  I : Finset (Fin (n+1))
  nonempty : I.Nonempty
  count : I.card ≤ (allDeltas x.cuts).length+1
  proposed : Fin (n+1) → ℝ

def Assignment.label {x : CutGroup τ n select} (a : Assignment x) : Label n :=
  insertImage x.src a.I a.nonempty (fun i => align i (a.proposed i))

theorem assigned_charge {X : Type} (ht : 0 < τ) (group : X → CutGroup τ n select)
    (inj : Function.Injective group) (choices : ∀ i, Assignment (group i))
    {T : ℝ} (hn : 1 ≤ log (n+1:ℝ)) (ht1 : 1 ≤ T) (tr : 6*(100*log (n+1:ℝ)) ≤ T)
    (W : Label n → ℝ) (pos : ∀ i, 0 ≤ W i) (f : X → ℝ)
    (price : ∀ i, priced T (group i) (choices i).label (W (choices i).label) (f i)) :
    Charged (n+1) W f := by
  refine group_charge ht group inj (fun i => (choices i).label) ?_ ?_ hn ht1 tr W pos f price
  · intro i
    exact (insert_count _ _ (choices i).nonempty _).trans (choices i).count
  · intro i
    exact insert_preserves _ _ (choices i).nonempty _

#print axioms assigned_charge
end
end LongRunVariance.Symbol
