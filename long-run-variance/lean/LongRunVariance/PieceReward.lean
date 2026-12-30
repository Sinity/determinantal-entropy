import LongRunVariance.PieceShift

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
open scoped Classical
variable {N L τ : ℝ} {a : ℤ → ℕ → ℝ} {b m : ℕ} {u : ℤ} {ps : List Piece}

def rewardSum (N τ : ℝ) (a : ℤ → ℕ → ℝ) (ps : List Piece) :=
  (ps.map fun p => reward N τ (running (fun i => a p.level (p.start+i)) p.len)).sum

lemma reward_count (N τ : ℝ) (a : ℤ → ℕ → ℝ) (ps : List Piece) :
    rewardSum N τ a ps = activeCount τ a ps*(1000*N) - ps.length*(3*N) := by
  induction ps with
  | nil => simp [rewardSum,activeCount]
  | cons p ps ih =>
    have e : rewardSum N τ a (p::ps) =
        reward N τ (running (fun i => a p.level (p.start+i)) p.len) + rewardSum N τ a ps := rfl
    rw [e,ih,reward]
    by_cases h : Piece.active τ a p
    · have h' := h
      unfold Piece.active at h'
      simp [activeCount,h,h'] <;> ring
    · have h' := h
      unfold Piece.active at h'
      simp [activeCount,h,h'] <;> ring

theorem run_reward (hn : 0 ≤ N) (ht : 0 < τ) (t : Traversal τ a b m u ps)
    (bad : BadRun τ a b m u) :
    900*activeCount τ a ps*N ≤ rewardSum N τ a ps := by
  have g : (ps.length:ℝ) ≤ 2*activeCount τ a ps := by exact_mod_cast (t.count ht bad).2
  rw [reward_count]
  linarith [mul_le_mul_of_nonneg_right g hn,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (activeCount τ a ps)) hn]

#print axioms run_reward
end
end LongRunVariance.Symbol.Propagation
