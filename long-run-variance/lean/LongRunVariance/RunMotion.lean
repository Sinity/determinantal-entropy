import LongRunVariance.PieceMotion

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {τ B : ℝ} {a : ℤ → ℕ → ℝ} {b m : ℕ} {u : ℤ} {ps : List Piece}

def FlatPieces (w : ℕ → ℝ) (B : ℝ) (ps : List Piece) :=
  ∀ p ∈ ps, ∃ x, (∀ i < p.len, w (p.start+i+1) = x) ∧ |x-(p.level:ℝ)/2| ≤ B

theorem run_motion (ht : 0 < τ) (h : Traversal τ a b m u ps) (w : ℕ → ℝ)
    (flat : FlatPieces w B ps) :
    motion w b m + |w (b+m)-(((u+(ps.map Piece.delta).sum:ℤ):ℝ)/2)| ≤
      |w b-(u:ℝ)/2| + (ps.map fun p => |(p.delta:ℝ)|/2).sum + 2*ps.length*B := by
  induction h with
  | done => simp [motion]
  | @cons b m u d ps hm tail ih =>
    let p := nextPiece τ a b m u d
    have le : p.len ≤ m := (first_hit τ (fun i => a u (b+i)) m).1.1
    have pos : 0 < p.len := cut_positive ht _ hm
    obtain ⟨x,e,r⟩ := flat p List.mem_cons_self
    have q := motion_pay pos ((u:ℝ)/2) ((d:ℝ)/2) x B (w := w) (b := b) e r
    have g := ih (fun z hz => flat z (List.mem_cons_of_mem _ hz))
    change motion w (b+p.len) (m-p.len) + |w (b+p.len+(m-p.len))-_|
      ≤ |w (b+p.len)-((u+d:ℤ):ℝ)/2| + _ + _ at g
    rw [show b+p.len+(m-p.len)=b+m by omega,show ((u+d:ℤ):ℝ)/2 = (u:ℝ)/2+(d:ℝ)/2 by rw [Int.cast_add,add_div]] at g
    have split : motion w b m = motion w b p.len + motion w (b+p.len) (m-p.len) := by
      conv => lhs; rw [← Nat.add_sub_of_le le]
      exact motion_add _ _ _ _
    rw [split,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one]
    change _ + |w (b+m)-(((u+(d+(ps.map Piece.delta).sum):ℤ):ℝ)/2)| ≤
      _ + (|(d:ℝ)|/2 + _) + _
    rw [← add_assoc u]
    have ed : |(d:ℝ)/2| = |(d:ℝ)|/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [ed] at q
    linarith

#print axioms run_motion
end
end LongRunVariance.Symbol.Propagation
