import Value
namespace Finite28.Fast
open Lean.Grind
set_option linter.unusedSectionVars false
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
variable (f : Embed R) (a : Nat → R)

def factor (s : State) := f.q (p ^ s.singles) * monomial a s.closed

theorem closeV (s : State) (l : P) :
    factor f a s * V f a (close s.run l) =
    f.q 843779 * factor f a (finish s) * V f a l := by
  induction l with
  | nil => simp only [close,List.map_nil,nilV]; grind
  | cons b l ih =>
    unfold close at *
    rw [List.map_cons,consV,consV]
    generalize he : s.run = j at *
    simp only [factor,finish,he] at *
    match j with
    | 0 =>
      simp only [show (0:Nat) < 2 by decide,ite_true,show ((0:Nat) == 1) = false by decide,
        Bool.false_eq_true,ite_false,Rat.natCast_mul,Rat.natCast_ofNat] at *
      simp only [f.mul]; grind
    | 1 =>
      have hp : f.q 305026 = f.q 843779 * f.q p := by
        rw [← f.mul,show (305026:Rat) = 843779*p by decide +kernel]
      simp only [show (1:Nat) < 2 by decide,ite_true,beq_self_eq_true,
        Rat.natCast_mul,Rat.natCast_ofNat,f.mul,Rat.pow_succ,hp] at *
      grind
    | j+2 =>
      have e : monomial a (((j+2)::s.closed).mergeSort) = a (j+2)*monomial a s.closed :=
        permute a (List.mergeSort_perm _ _)
      simp only [show ¬ j+2 < 2 by omega,ite_false,
        show (j+2 == 1) = false by simp, Bool.false_eq_true,
        Rat.natCast_mul,Rat.natCast_ofNat,f.mul,insM,e] at *
      grind

theorem scanV (w : List Bool) (s : State) :
    factor f a s * V f a (scan w s.run s.last) =
    f.q (843779 ^ (w.length+1)) * mass f (monomial a) w s := by
  induction w generalizing s with
  | nil =>
    rw [scan,closeV,consV,nilV,mass]
    simp only [factor,List.length_nil,monomial,Rat.natCast_ofNat,f.zero,f.one,
      show (843779:Rat) ^ (0+1) = 843779 by decide +kernel]
    grind
  | cons b w ih =>
    have ht := ih (takeSite s)
    have hs := ih (skip s)
    rw [show factor f a (takeSite s) = factor f a s from rfl] at ht
    have ec := closeV f a s (scan w 0 false)
    cases b <;> cases h : s.last <;>
      simp only [scan,mass,skip,h,Bool.false_eq_true,ite_false,ite_true,List.length_cons,
        timesV,addV,negV,nilV,Rat.natCast_ofNat,Rat.pow_succ,f.mul,takeSite] at ht hs ⊢
    · have e : (finish s).run = 0 ∧ (finish s).last = false := by
        unfold finish
        split <;> simp [*]
      rw [e.1,e.2] at hs
      grind
    · simp only [factor] at *
      grind
    · simp only [factor] at *
      grind
    · grind
end Finite28.Fast
