import LongRunVariance.CutWeight

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped Classical
variable {τ R N L C : ℝ} {z : ℕ → Option ℝ} {m : ℕ} {u : ℤ} {ps : List Piece} {A : ℤ → ℝ}

def cutValue (A : ℤ → ℝ) (b : ∀ p ∈ ps, PieceControlled R (scoreAtLevel N L z) p) :=
  (∏ i, exp (readSegment b i).startLog) *
    ∏ i, pieceKernel (readSegment b i) A (ps.get i).delta

def cutWeight (A : ℤ → ℝ) (N L : ℝ) (z : ℕ → Option ℝ) (u : ℤ)
    (ps : List Piece) (v : Fin m → ℤ) :=
  if ∀ p ∈ ps, follows (pathAt u v) p then walkWeight A N L z u v else 0

theorem cut_sum (hr : 0 < R) (hn : 0 ≤ N) (hc : 0 ≤ C) (strip : Strip (onOdd A) R C)
    (h : Traversal τ (scoreAtLevel N L z) 0 m u ps)
    (b : ∀ p ∈ ps, PieceControlled R (scoreAtLevel N L z) p) :
    HasSum (cutWeight (m := m) A N L z u ps) (cutValue A b) := by
  have g := (piece_product hr hn hc strip (fun i => (ps.get i).len)
    (readSegment b) (fun i => (ps.get i).delta)).1
  exact ((cutRead h).hasSum_iff.mpr (g.mul_left _)).congr_fun (fiber_weight A h b)

theorem cut_bound (hr : 0 < R) (hn : 0 ≤ N) (hc : 0 ≤ C) (strip : Strip (onOdd A) R C)
    (h : Traversal τ (scoreAtLevel N L z) 0 m u ps)
    (b : ∀ p ∈ ps, PieceControlled R (scoreAtLevel N L z) p) :
    |cutValue A b| ≤ exp (∑ i, (readSegment b i).startLog) *
      (C^m*exp (-(∑ i, |((ps.get i).delta:ℝ)|/2)/(2*R))) := by
  have g := (piece_product hr hn hc strip (fun i => (ps.get i).len)
    (readSegment b) (fun i => (ps.get i).delta)).2
  have e : (∑ i, (ps.get i).len) = (ps.map Piece.len).sum := by
    rw [← List.sum_ofFn,← Function.comp_def,← List.map_ofFn,List.ofFn_get]
  rw [e,h.lengths] at g
  rw [cutValue,← Real.exp_sum,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left g (exp_pos _).le

#print axioms cut_sum
#print axioms cut_bound
end
end LongRunVariance.Symbol.Propagation
