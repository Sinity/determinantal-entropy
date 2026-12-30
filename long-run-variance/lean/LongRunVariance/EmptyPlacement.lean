import LongRunVariance.PieceOrder
import LongRunVariance.RunGain
import LongRunVariance.RunMotion
import LongRunVariance.LossGeometry

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped Classical
variable {n : ℕ} {R N L T : ℝ} {s : Fin (n+1) → ℤ}

def startSlot (n : ℕ) (p : Piece) : Fin (n+1) := ⟨min p.start n,by omega⟩

def emptySlots (p : EmptyIndex R N L s) :=
  insert (Fin.last n) (p.val.val.map (startSlot n)).toFinset

def emptyPropose (T : ℝ) (p : EmptyIndex R N L s) (i : Fin (n+1)) :=
  pieceProposal N L T (1/(100*R)) (padData (observed s)) (pieceAt p.val.val i.val)

def emptyAssign (hr : 0 < R) (T : ℝ) (p : EmptyIndex R N L s) :
    Assignment (emptyCode hr p) where
  I := emptySlots p
  nonempty := insert_nonempty _ _
  proposed := emptyPropose T p
  count := by
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (List.toFinset_card_le _).trans
    simp [emptyCode,allDeltas,displacements]

def virtualPath (T : ℝ) (p : EmptyIndex R N L s) : ℕ → ℝ
  | 0 => 0
  | k+1 =>
    let q := pieceAt p.val.val k
    aligned (startSlot n q) (pieceProposal N L T (1/(100*R)) (padData (observed s)) q)

lemma virtual_placed (T : ℝ) (p : EmptyIndex R N L s) :
    Placed N L T (1/(100*R)) (padData (observed s)) n (virtualPath T p) p.val.val := by
  intro q hq
  refine ⟨startSlot n q,?_⟩
  intro k hk
  rw [virtualPath,p.val.property.at_eq hq (Nat.le_add_right _ _) (Nat.add_lt_add_left hk _)]

lemma Placed.flat {τ : ℝ} {z : ℕ → Option ℝ} {w : ℕ → ℝ} {ps : List Piece}
    (hn : 0 ≤ N) (ht : 1 ≤ T) (hs : T*τ = 1000*N) (hu : τ ≤ N)
    (g : Placed N L T τ z n w ps) : FlatPieces w (T+1) ps := by
  intro p hp
  obtain ⟨i,e⟩ := g p hp
  exact ⟨_,e,(propose_gain hn ht hs hu i (pieceScore N L z p) ((p.level:ℝ)/2)).1⟩

#print axioms virtual_placed
#print axioms Placed.flat
end
end LongRunVariance.Symbol.Propagation
