import RunCaps
import Shapes

namespace Finite28
open Lean.Grind
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- Product of the components already separated from the unread part. -/
def settled (C : List Bool → List Bool → R) (s : State) : R :=
  I C [true] ^ s.singles * monomial (runMass C) s.closed

/-- The mask still coupled to the unread sites x. With no pending run,
the extra leading hole is harmless by stationarity. -/
def pending (s : State) (x : List Bool) :=
  runMask s.run ++ (if s.last then x else false :: x)

def continuation (C : List Bool → List Bool → R) (x : List Bool) : Option State → R
  | none => 0
  | some s => settled C s * I C (pending s x)

variable {C : List Bool → List Bool → R} (h : Law C)
include h

theorem Law.settle_finish (s : State) :
    settled C (finish s) = settled C s * runMass C s.run := by
  match e : s.run with
  | 0 => simp only [settled, finish, e, h.run_zero, Semiring.mul_one]
  | 1 =>
    simp only [settled, finish, e, h.run_one, Semiring.pow_succ]
    grind
  | j+2 =>
    have ins : monomial (runMass C) (((j+2) :: s.closed).mergeSort) =
        runMass C (j+2) * monomial (runMass C) s.closed :=
      permute _ (List.mergeSort_perm _ _)
    simp only [settled, finish, e, ins]
    grind

/-- Each transition is valid for *all* remaining masks, including the empty one. -/
theorem Law.advance_mass (b : Bool) (x : List Bool) {o : Option State} (ho : ready o) :
    continuation C (b :: x) o = continuation C x (advance o b) := by
  cases o with
  | none => rfl
  | some s =>
    change ScanOK s at ho
    cases b <;> cases e : s.last <;> simp only [advance, skip, e, Bool.false_eq_true,
      ite_true, ite_false, continuation]
    · -- Second free site. Close the pending component.
      have g := h.gap (runMask s.run) x
      simp only [List.append_assoc, List.cons_append, List.nil_append] at g
      simp only [pending, e, Bool.false_eq_true, ite_false, ho.closed_ok.2.1,
        ho.closed_ok.2.2, runMask, List.nil_append, h.initial, g, h.settle_finish,
        Semiring.mul_assoc]
      rfl
    · -- First free site. Keep the pending component.
      simp only [pending, e, ite_true]
      rfl
    · -- Start or extend a component.
      simp only [pending, e, Bool.false_eq_true, ite_false, takeSite, ite_true, runMask,
        List.append_assoc, List.cons_append, List.nil_append]
      rfl
    · -- The live run ends at the preceding site, so this selection is forbidden.
      have pos := ho.live e
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      have z := h.adjacent (runMask j ++ [false]) x
      simp only [List.append_assoc, List.cons_append, List.nil_append] at z
      simp only [pending, e, ite_true, hj, runMask, List.append_assoc, List.cons_append,
        List.nil_append, z, Semiring.mul_zero]

theorem Law.fold_mass (v x : List Bool) {o : Option State} (ho : ready o) :
    continuation C (v ++ x) o = continuation C x (v.foldl advance o) := by
  induction v generalizing o with
  | nil => rfl
  | cons b v ih =>
    rw [List.cons_append, List.foldl_cons, h.advance_mass b _ ho]
    exact ih (ready_advance ho b)

theorem Law.read_mass (v x : List Bool) :
    I C (v ++ x) = continuation C x (readPrefix v) := by
  have start : ready (some {}) := ready_read []
  rw [readPrefix, ← h.fold_mass v x start]
  change I C (v ++ x) = (I C [true] ^ (0 : Nat) * 1) * I C (false :: (v ++ x))
  rw [Semiring.pow_zero, Semiring.one_mul, Semiring.one_mul, h.initial]

/-- Terminal factorization at the actual density, before fixing a certificate. -/
theorem Law.factor (v : List Bool) :
    I C v = match readPrefix v with
      | none => 0
      | some s => settled C (finish s) := by
  have t := h.read_mass v []
  rw [List.append_nil] at t
  rw [t]
  cases readPrefix v with
  | none => rfl
  | some s =>
    simp only [continuation, h.settle_finish]
    cases e : s.last <;> simp only [pending, e, ite_true, Bool.false_eq_true,
      ite_false, h.final, List.append_nil, runMass]

theorem Law.terminal (f : Embed R) (density : I C [true] = f.q p) (v : List Bool) :
    C v [] = inclusion f (runMass C) v := by
  change I C v = _
  rw [h.factor, inclusion]
  cases readPrefix v with
  | none => rfl
  | some s => simp only [settled, density, f.q_pow]

theorem Law.cylinders (f : Embed R) (density : I C [true] = f.q p) (n : Nat) :
    Cylinders f (runMass C) n C where
  terminal v _ := h.terminal f density v
  one v w _ := h.one v w
  split v w _ := h.split v w
  nonneg w _ := h.nonneg [] w

#print axioms Law.read_mass
#print axioms Law.factor
#print axioms Law.terminal
#print axioms Law.cylinders
end Finite28
