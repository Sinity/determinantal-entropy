import LongRunVariance.CountCuts
import LongRunVariance.Encode

namespace LongRunVariance.Symbol
noncomputable section

structure CutRun (τ : ℝ) where
  run : Run
  pieces : List Piece
  traversal : run.valid τ pieces
  bad : BadRun τ run.scores run.start run.len run.level

variable {τ : ℝ} {n : ℕ}

def CutRun.crossings (r : CutRun τ) := activeCount τ r.run.scores r.pieces

def totalActive (rs : List (CutRun τ)) := (rs.map CutRun.crossings).sum
def allDeltas (rs : List (CutRun τ)) := displacements (rs.map CutRun.pieces)

lemma cut_count (ht : 0 < τ) (rs : List (CutRun τ)) :
    rs.length ≤ totalActive rs ∧ (allDeltas rs).length ≤ 2*totalActive rs := by
  induction rs with
  | nil => simp [totalActive,allDeltas,displacements]
  | cons r rs ih =>
    have g : 1 ≤ r.crossings ∧ r.pieces.length ≤ 2*r.crossings :=
      Traversal.count r.traversal ht r.bad
    simp only [totalActive,allDeltas,displacements,List.map_cons,List.sum_cons,
      List.flatten_cons,List.length_map,List.length_append,List.length_cons] at ih ⊢
    constructor <;> omega

def packCuts (ht : 0 < τ) (rs : List (CutRun τ)) (hr : rs ≠ [])
    (added : List (Fin (n+1))) (h : added.length ≤ (allDeltas rs).length+1) : Changes n := by
  have g := cut_count ht rs
  have pos : 0 < rs.length := List.length_pos_iff.mpr hr
  exact ⟨totalActive rs - 1,added,allDeltas rs,by omega,by omega⟩

#print axioms cut_count
#print axioms packCuts
end
end LongRunVariance.Symbol
