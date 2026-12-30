import LongRunVariance.SideBound

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open scoped Classical
variable {m : ℕ} {R N L : ℝ} {u : ℤ} {z : Fin m → ℝ}

def sideSelection (R N L : ℝ) (u : ℤ) (z : Fin m → ℝ) :=
  if SideGood R N L u z then [] else [dataRun N L u z]

namespace SideClass

def code (hr : 0 < R) : SideClass R N L u z → List (CutRun (1/(100*R)))
  | .free _ => []
  | .fixed g p => [⟨dataRun N L u z,p.val,p.property,fixed_bad hr g⟩]

lemma selected (hr : 0 < R) (c : SideClass R N L u z) :
    (c.code hr).map CutRun.run = sideSelection R N L u z := by
  cases c with
  | free g => simp [code,sideSelection,g]
  | fixed g p => simp [code,sideSelection,g]

lemma empty_iff (hr : 0 < R) (c : SideClass R N L u z) :
    c.code hr = [] ↔ SideGood R N L u z := by
  cases c with
  | free g => simp [code,g]
  | fixed g p => simp [code,g]

lemma consume (hr : 0 < R) (c d : SideClass R N L u z)
    {a b : List (CutRun (1/(100*R)))} (e : c.code hr ++ a = d.code hr ++ b) :
    c = d ∧ a = b := by
  cases c with
  | free g =>
    cases d with
    | free => exact ⟨rfl,e⟩
    | fixed h => exact (h g).elim
  | fixed g p =>
    cases d with
    | free h => exact (g h).elim
    | fixed h q =>
      simp only [code,List.cons_append,List.nil_append,List.cons.injEq] at e
      have t : p = q := Subtype.ext (congrArg CutRun.pieces e.1)
      exact ⟨by rw [t],e.2⟩

def distance {τ : ℝ} (rs : List (CutRun τ)) :=
  ((allDeltas rs).map fun d : ℤ => |(d:ℝ)|/2).sum

lemma distance_append {τ : ℝ} (a b : List (CutRun τ)) :
    distance (a++b) = distance a + distance b := by
  simp [distance,allDeltas,displacements]

lemma distance_code (hr : 0 < R) (c : SideClass R N L u z) :
    distance (c.code hr) = c.travel := by
  cases c <;> simp [distance,allDeltas,displacements,code,travel,pieces,Function.comp_def]

#print axioms consume
#print axioms distance_code
end SideClass
end
end LongRunVariance.Symbol.Propagation
