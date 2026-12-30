import LongRunVariance.JetDescent
import LongRunVariance.JetTop

namespace LongRunVariance.Symbol.Propagation
noncomputable section

theorem jet_edge (m : ℕ) (hm : m ≤ 46) (t : ℝ) (ht : |t| ≤ 1) :
    ‖angleJet m t‖ ≤ edgeConst*(1-|t|)^(47-m) := by
  induction hm using Nat.decreasingInduction generalizing t with
  | self => simpa using jet_top ht
  | of_succ m hm ih =>
    rw [show 47-m = (47-(m+1))+1 by omega]
    exact jet_descent hm edgeConst_pos.le ih t ht

#print axioms jet_edge
end
end LongRunVariance.Symbol.Propagation
