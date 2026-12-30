import LongRunVariance.PieceReward

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {N L T τ : ℝ} {z : ℕ → Option ℝ} {m n : ℕ} {u : ℤ} {ps : List Piece}

def Placed (N L T τ : ℝ) (z : ℕ → Option ℝ) (n : ℕ) (w : ℕ → ℝ) (ps : List Piece) :=
  ∀ p ∈ ps, ∃ i : Fin (n+1), ∀ k < p.len,
    w (p.start+k+1) = aligned i (pieceProposal N L T τ z p)

def logBlock (N L : ℝ) (z : ℕ → Option ℝ) (w : ℕ → ℝ) (p : Piece) :=
  ∑ i : Fin p.len, siteLog N L (w (p.start+i.val+1)) (z (p.start+i.val))

lemma log_blocks (N L : ℝ) (z : ℕ → Option ℝ) (w : ℕ → ℝ)
    {a : ℤ → ℕ → ℝ} (t : Traversal τ a 0 m u ps) :
    (ps.map (logBlock N L z w)).sum = ∑ i : Fin m, siteLog N L (w (i.val+1)) (z i.val) := by
  let e := Equiv.ofBijective _ (cut_bijective t)
  rw [← SideClass.sum_get,← e.sum_comp,Fintype.sum_sigma]
  rfl

theorem run_gain (hn : 0 ≤ N) (ht : 1 ≤ T) (hs : T*τ = 1000*N) (hu : τ ≤ N)
    (hp : 0 < τ) (hl : L^2 = (n+1:ℝ)*T^2) (hm : m ≤ n+1)
    (t : Traversal τ (scoreAtLevel N L z) 0 m u ps)
    (bad : BadRun τ (scoreAtLevel N L z) 0 m u) (w : ℕ → ℝ)
    (place : Placed N L T τ z n w ps) :
    900*activeCount τ (scoreAtLevel N L z) ps*N ≤
      (∑ i : Fin m, siteLog N L (w (i.val+1)) (z i.val)) -
      (ps.map (SideClass.logAt N L z)).sum := by
  apply (run_reward hn hp t bad).trans
  rw [← log_blocks N L z w t,rewardSum,← SideClass.sum_get,← SideClass.sum_get,
    ← SideClass.sum_get,← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  let p := ps.get j
  have h : p ∈ ps := List.get_mem ps j
  obtain ⟨i,e⟩ := place p h
  have a := (t.range_bound p h).2
  have g := (shifted_gain hn ht hs hu hl z p (by omega) i).2
  have eq : logBlock N L z w p = pieceLog N L z p (aligned i (pieceProposal N L T τ z p)) := by
    exact sum_congr rfl fun k _ => by rw [e k.val k.isLt]
  rw [show ps.get j = p from rfl,eq]
  exact g

#print axioms run_gain
end
end LongRunVariance.Symbol.Propagation
