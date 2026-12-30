import LongRunVariance.RecordPartition
import LongRunVariance.EmptyCuts
import LongRunVariance.BadBaseline

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
variable {n : ℕ} {R N L T C : ℝ} {A : ℤ → ℝ}

abbrev Failed (R N L : ℝ) (s : Fin (n+1) → ℤ) := ↥((controlledLabels R N L s)ᶜ)

abbrev GroupIndex (R N L : ℝ) (s : Fin (n+1) → ℤ) :=
  Σ i : Failed R N L s, Grouping R N L s i.val.2

def EmptyGood (R N L : ℝ) (s : Fin (n+1) → ℤ) :=
  ∀ i, |suffixScore N L (observed s) i| ≤ 2*(1/(100*R))

abbrev EmptyIndex (R N L : ℝ) (s : Fin (n+1) → ℤ) :=
  {p : EmptyCuts s N L (1/(100*R)) // ¬ EmptyGood R N L s ∧ totalDelta p = ending s}

abbrev LossIndex (R N L : ℝ) (s : Fin (n+1) → ℤ) :=
  GroupIndex R N L s ⊕ EmptyIndex R N L s

def emptyValue (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (A : ℤ → ℝ) (η : ℝ) (s : Fin (n+1) → ℤ) (p : EmptyIndex R N L s) :=
  (1-η)^(n+1)*cutValue A (pieces_controlled (z := padData (observed s)) hr hn hl le p.val.property)

def groupValue (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (strip : Strip (onOdd A) R C) (ht : 1 ≤ T) (η : ℝ) (s : Fin (n+1) → ℤ)
    (i : GroupIndex R N L s) :=
  recordValue hr hn hl le strip ht η i.1.val.1.property s i.1.val.2 i.2

def lossValue (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (strip : Strip (onOdd A) R C) (ht : 1 ≤ T) (η : ℝ) (s : Fin (n+1) → ℤ) :
    LossIndex R N L s → ℝ :=
  Sum.elim (groupValue hr hn hl le strip ht η s) (emptyValue hr hn hl le A η s)

end
end LongRunVariance.Symbol.Propagation
