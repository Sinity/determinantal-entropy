import Law

namespace Finite28
open Lean.Grind
set_option linter.unusedSectionVars false

/-- j required sites spaced two apart. The initial free site makes extension
uniform even when starting a run from zero. -/
def runMask : Nat → List Bool
  | 0 => []
  | j+1 => runMask j ++ [false, true]

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def runMass (C : List Bool → List Bool → R) (j : Nat) : R := I C (runMask j)

variable {C : List Bool → List Bool → R} (h : Law C)
include h

theorem Law.run_zero : runMass C 0 = 1 := h.norm

theorem Law.run_one : runMass C 1 = I C [true] := h.initial [true]

theorem Law.run_lo (j : Nat) : 0 ≤ runMass C j := h.nonneg _ []

/-- Free the penultimate site. The two holes immediately after the shorter
run separate it from the final site, with one more free site to spare. -/
theorem Law.run_step (j : Nat) : runMass C (j+2) ≤ runMass C j * I C [true] := by
  have t := h.free (runMask j ++ [false]) [false, true]
  have g := h.gap (runMask j) [false, true]
  rw [h.initial] at g
  simp only [runMass, runMask, List.append_assoc, List.cons_append, List.nil_append] at t g ⊢
  exact Std.le_trans t (Std.le_of_eq g)

theorem Law.run_cap : ∀ j : Nat, runMass C j ≤ I C [true] ^ ((j+1)/2)
  | 0 => by
    change runMass C 0 ≤ I C [true] ^ (0 : Nat)
    rw [h.run_zero, Semiring.pow_zero]
    exact Std.le_refl _
  | 1 => by
    change runMass C 1 ≤ I C [true] ^ (1 : Nat)
    rw [h.run_one, Semiring.pow_one]
    exact Std.le_refl _
  | j+2 => by
    rw [show (j+2+1)/2 = (j+1)/2 + 1 by omega, Semiring.pow_succ]
    exact Std.le_trans (h.run_step j)
      (OrderedRing.mul_le_mul_of_nonneg_right (Law.run_cap j) (h.nonneg [true] []))

omit h in
theorem Embed.q_pow (f : Embed R) (x : Rat) (k : Nat) : f.q (x ^ k) = (f.q x) ^ k := by
  induction k with
  | zero => rw [Rat.pow_zero, f.one, Semiring.pow_zero]
  | succ k ih => rw [Rat.pow_succ, f.mul, ih, Semiring.pow_succ]

theorem Law.run_hi (f : Embed R) (density : I C [true] = f.q p) (j : Nat) :
    runMass C j ≤ f.q (p ^ ((j+1)/2)) := by
  rw [f.q_pow, ← density]
  exact h.run_cap j

#print axioms Law.run_lo
#print axioms Law.run_cap
#print axioms Law.run_hi
end Finite28
