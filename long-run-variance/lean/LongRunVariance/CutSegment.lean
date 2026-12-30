import LongRunVariance.Segment
import LongRunVariance.CutPath

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {R N L τ : ℝ} {z : ℕ → Option ℝ}

def scoreAtLevel (N L : ℝ) (z : ℕ → Option ℝ) (u : ℤ) (i : ℕ) :=
  siteScore N L ((u:ℝ)/2) (z i)

lemma level_small (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ τ) (z : ℕ → Option ℝ)
    (u : ℤ) (i : ℕ) : |scoreAtLevel N L z u i| ≤ τ := by
  unfold scoreAtLevel
  cases z i with
  | none => simpa [siteScore] using (div_nonneg hn hl.le).trans le
  | some x => exact score_small hn hl le _ _

def segmentOf (N L : ℝ) (z : ℕ → Option ℝ) (p : Piece)
    (h : PieceControlled R (scoreAtLevel N L z) p) : Segment R N L p.len :=
  ⟨(p.level:ℝ)/2,fun j => z (p.start+j.val),h⟩

lemma pieces_controlled (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    {b m : ℕ} {u : ℤ} {ps : List Piece} (t : Traversal (1/(100*R)) (scoreAtLevel N L z) b m u ps) :
    ∀ p ∈ ps, PieceControlled R (scoreAtLevel N L z) p := by
  exact traversal_control hr (by positivity) (by field_simp <;> norm_num) (level_small hn hl le z) t

def Segment.startLog {m : ℕ} (x : Segment R N L m) := ∑ i, siteLog N L x.start (x.data i)

theorem segment_weight {m : ℕ} (x : Segment R N L m) (A : ℤ → ℝ) (v : Fin m → ℤ) :
    exp x.startLog * x.term A v =
    ∏ i, A (v i)*exp (siteLog N L (x.start+heightDelta v i) (x.data i)) := by
  simp only [Segment.term,Segment.startLog,Segment.ratioAt,prod_mul_distrib,
    ← Real.exp_sum,sum_sub_distrib]
  rw [mul_left_comm,← exp_add]
  ring_nf

#print axioms pieces_controlled
#print axioms segment_weight
end
end LongRunVariance.Symbol.Propagation
