import LongRunVariance.PieceBudget

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped Classical
variable {N L T τ : ℝ} {n : ℕ}

def propose (T τ a u : ℝ) := if τ ≤ |a| then shiftLevel T a u else u

def reward (N τ a : ℝ) := (if τ ≤ |a| then 1000*N else 0) - 3*N

lemma propose_gain (hn : 0 ≤ N) (ht : 1 ≤ T) (hs : T*τ = 1000*N) (hu : τ ≤ N)
    (i : Fin (n+1)) (a u : ℝ) :
    let ε := aligned i (propose T τ a u)-u
    |ε| ≤ T+1 ∧ reward N τ a + 2*N ≤ ε*a := by
  dsimp only [propose,reward]
  by_cases h : τ ≤ |a|
  · rw [if_pos h,if_pos h]
    have g := align_active i ht h u
    exact ⟨g.1,by linarith [g.2]⟩
  · rw [if_neg h,if_neg h]
    exact ⟨(align_close i _).trans (by linarith),by linarith [align_inactive i (le_of_not_ge h) u]⟩

def pieceProposal (N L T τ : ℝ) (z : ℕ → Option ℝ) (p : Piece) :=
  propose T τ (pieceScore N L z p) ((p.level:ℝ)/2)

theorem shifted_gain (hn : 0 ≤ N) (ht : 1 ≤ T) (hs : T*τ = 1000*N) (hu : τ ≤ N)
    (hl : L^2 = (n+1:ℝ)*T^2) (z : ℕ → Option ℝ) (p : Piece) (hm : p.len ≤ n+1)
    (i : Fin (n+1)) :
    let w := aligned i (pieceProposal N L T τ z p)
    |w-(p.level:ℝ)/2| ≤ T+1 ∧ reward N τ (pieceScore N L z p) ≤
      pieceLog N L z p w - SideClass.logAt N L z p := by
  intro w
  have g := propose_gain hn ht hs hu i (pieceScore N L z p) ((p.level:ℝ)/2)
  have e := piece_log_gain hn L z p (w-(p.level:ℝ)/2)
  rw [show (p.level:ℝ)/2+(w-(p.level:ℝ)/2) = w by ring] at e
  have c := piece_curvature hn ht hl hm (show |w-(p.level:ℝ)/2| ≤ T+1 from g.1)
  exact ⟨g.1,by linarith [show reward N τ (pieceScore N L z p)+2*N ≤
    (w-(p.level:ℝ)/2)*pieceScore N L z p from g.2]⟩

#print axioms shifted_gain
end
end LongRunVariance.Symbol.Propagation
