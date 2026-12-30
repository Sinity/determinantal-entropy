import LongRunVariance.CutSegment
import LongRunVariance.CountCuts

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset

lemma suffix_bad {m : ℕ} {R : ℝ} (hr : 0 < R) (a : ℕ → ℝ)
    (i : Fin m) (h : 1/(4*R) < |tilt (fun j : Fin m => a j.val) i|) :
    ∃ r ≤ m, 1/(100*R) ≤ |running a r| := by
  by_contra! p
  have g : ∀ j : Fin m, |partialSums (fun l : Fin m => a l.val) j| ≤ 2*(1/(100*R)) := by
    intro j
    rw [prefix_running]
    have e := p (j.val+1) j.isLt
    linarith [abs_nonneg (running a (j.val+1))]
  have b := tilt_bound _ (by positivity) g i
  exact h.not_ge (b.trans (by field_simp <;> norm_num))

def padData {m : ℕ} (f : Fin m → ℝ) (i : ℕ) :=
  if h : i < m then some (f ⟨i,h⟩) else none

def dataRun {m : ℕ} (N L : ℝ) (u : ℤ) (f : Fin m → ℝ) : Run :=
  ⟨0,m,u,scoreAtLevel N L (padData f)⟩

theorem data_bad {m : ℕ} {R : ℝ} (hr : 0 < R) (N L : ℝ) (u : ℤ) (f : Fin m → ℝ)
    (i : Fin m) (h : 1/(4*R) < |tilt (scores N L ((u:ℝ)/2) f) i|) :
    let x := dataRun N L u f
    BadRun (1/(100*R)) x.scores x.start x.len x.level := by
  intro x
  apply suffix_bad hr (fun k => x.scores x.level (x.start+k)) i
  simpa only [x,dataRun,scoreAtLevel,padData,Nat.zero_add,dif_pos (Fin.isLt _),Fin.eta,
    siteScore,scores] using! h

#print axioms data_bad
end
end LongRunVariance.Symbol.Propagation
