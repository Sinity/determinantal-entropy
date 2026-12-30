import LongRunVariance.SideWalk
import LongRunVariance.EndCuts

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped Classical
variable {m : ℕ} {R N L C : ℝ} {u : ℤ} {z : Fin m → ℝ} {A : ℤ → ℝ}

abbrev SideCuts (R N L : ℝ) (u : ℤ) (z : Fin m → ℝ) :=
  Cuts (1/(100*R)) (scoreAtLevel N L (padData z)) m u

inductive SideClass (R N L : ℝ) (u : ℤ) (z : Fin m → ℝ) where
  | free (g : SideGood R N L u z)
  | fixed (g : ¬ SideGood R N L u z) (p : SideCuts R N L u z)

def classifySide (hr : 0 < R) (N L : ℝ) (u : ℤ) (z : Fin m → ℝ) (v : Fin m → ℤ) :
    SideClass R N L u z :=
  if g : SideGood R N L u z then .free g
  else .fixed g (chooseCuts (by positivity) _ _ v)

namespace SideClass

def remaining : SideClass R N L u z → ℕ
  | .free _ => m
  | .fixed _ _ => 0

def offset : SideClass R N L u z → ℤ
  | .free _ => 0
  | .fixed _ p => totalDelta p

def residual : (c : SideClass R N L u z) → Interior R N L c.remaining
  | .free g => ⟨(u:ℝ)/2,z,g⟩
  | .fixed _ _ => noSteps R N L

def scale (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (A : ℤ → ℝ) : SideClass R N L u z → ℝ
  | .free _ => exp (sideLog N L u z)
  | .fixed _ p => cutValue A (pieces_controlled (z := padData z) hr hn hl le p.property)

lemma size (c : SideClass R N L u z) : c.remaining ≤ m := by
  cases c <;> simp [remaining]

theorem fixed_bad (hr : 0 < R) (g : ¬ SideGood R N L u z) :
    BadRun (1/(100*R)) (scoreAtLevel N L (padData z)) 0 m u := by
  unfold SideGood at g
  push Not at g
  obtain ⟨i,h⟩ := g
  exact data_bad hr N L u z i h

end SideClass
end
end LongRunVariance.Symbol.Propagation
