import LongRunVariance.EndCuts
import LongRunVariance.Suffix

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L C τ : ℝ} {A : ℤ → ℝ}

def emptyScores (s : Fin (n+1) → ℤ) (N L : ℝ) :=
  scoreAtLevel N L (padData (observed s))

lemma empty_score_eq (s : Fin (n+1) → ℤ) (N L : ℝ) :
    pathScore N L s = fun i => emptyScores s N L 0 i.val := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [pathScore,emptyScores,scoreAtLevel,padData,siteScore]
  | cast j => simp [pathScore,emptyScores,scoreAtLevel,padData,siteScore]

theorem empty_bad (ht : 0 < τ) (s : Fin (n+1) → ℤ)
    (h : ¬ ∀ i, |suffixScore N L (observed s) i| ≤ 2*τ) :
    BadRun τ (emptyScores s N L) 0 (n+1) 0 := by
  by_contra g
  unfold BadRun at g
  simp only [zero_add] at g
  push Not at g
  apply h
  intro i
  rw [← path_suffix,empty_score_eq]
  have e := tilt_bound (fun j : Fin (n+1) => emptyScores s N L 0 j.val)
    (by positivity : 0 ≤ τ/2) (fun j => by
      rw [prefix_running]
      linarith [g (j.val+1) j.isLt]) i
  exact e.trans_eq (by ring)

abbrev EmptyCuts (s : Fin (n+1) → ℤ) (N L τ : ℝ) :=
  Cuts τ (emptyScores s N L) (n+1) 0

theorem empty_partition (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L)
    (le : N/L ≤ 1/(100*R)) (hc : 0 ≤ C) (ha : Summable A) (strip : Strip (onOdd A) R C)
    (η : ℝ) (s : Fin (n+1) → ℤ) (b : ℤ → ℝ) :
    HasSum (fun p : EmptyCuts s N L (1/(100*R)) =>
      (1-η)^(n+1)*(if totalDelta p = ending s then
        cutValue A (pieces_controlled (z := padData (observed s)) hr hn hl le p.property) else 0))
      (emptyWeight η A b (rawEdge N L) s) := by
  rw [empty_walk]
  exact (end_cuts (z := padData (observed s)) (m := n+1) (u := 0)
    hr hn hc (by positivity : 0 < 1/(100*R)) ha strip
    (fun p => pieces_controlled hr hn hl le p.property) (ending s)).mul_left _

#print axioms empty_bad
#print axioms empty_partition
end
end LongRunVariance.Symbol.Propagation
