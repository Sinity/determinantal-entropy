import LongRunVariance.Pieces
import LongRunVariance.PathTilt

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset

lemma prefix_running {m : ℕ} (a : ℕ → ℝ) (i : Fin m) :
    partialSums (fun j : Fin m => a j.val) i = running a (i.val+1) := by
  unfold partialSums running
  apply sum_bij (fun j _ => j.val)
  · intro j h
    exact mem_range.mpr (Nat.lt_succ.mpr (show j ≤ i from mem_Iic.mp h))
  · intro j _ k _ e
    exact Fin.ext e
  · intro j hj
    have e := mem_range.mp hj
    exact ⟨⟨j,by omega⟩,mem_Iic.mpr (show j ≤ i.val by omega),rfl⟩
  · intros; rfl

def PieceControlled (R : ℝ) (a : ℤ → ℕ → ℝ) (p : Piece) :=
  ∀ i, |tilt (fun j : Fin p.len => a p.level (p.start+j.val)) i| ≤ 1/(4*R)

lemma next_control {R τ : ℝ} (hr : 0 < R) (ht : 0 < τ) (small : 4*τ ≤ 1/(4*R))
    (a : ℤ → ℕ → ℝ) (bound : ∀ u i, |a u i| ≤ τ) (b m : ℕ) (u d : ℤ) :
    PieceControlled R a (nextPiece τ a b m u d) := by
  intro i
  apply le_trans _ small
  apply tilt_bound _ ht.le
  intro j
  let f (k : ℕ) := a u (b+k)
  exact (congrArg abs (prefix_running f j)).le.trans
    (cut_control ht f m (fun k _ => bound u (b+k)) _ j.isLt)

theorem traversal_control {R τ : ℝ} (hr : 0 < R) (ht : 0 < τ) (small : 4*τ ≤ 1/(4*R))
    {a : ℤ → ℕ → ℝ} (bound : ∀ u i, |a u i| ≤ τ)
    {b m : ℕ} {u : ℤ} {ps : List Piece} (t : Traversal τ a b m u ps) :
    ∀ p ∈ ps, PieceControlled R a p := by
  induction t with
  | done => simp
  | cons _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|e
    · exact next_control hr ht small a bound _ _ _ _
    · exact ih p e

lemma score_small {N L τ : ℝ} (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ τ) (z h : ℝ) :
    |edgeScore N L z h| ≤ τ := by
  rw [edgeScore,abs_mul,abs_of_nonneg (div_nonneg hn hl.le)]
  exact (mul_le_of_le_one_right (div_nonneg hn hl.le) (score_abs _)).trans le

#print axioms traversal_control
end
end LongRunVariance.Symbol.Propagation
