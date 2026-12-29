import Certificate34

namespace Finite28
open Lean.Grind

theorem target34 : p = 305026 / 843779 ∧ 0 < p ∧ p < 72299997 / 200000000 ∧
    723 / 2000 - p = 217 / 1687558000 ∧ p < 723 / 2000 := by
  decide +kernel

example {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (f : Embed R) (a : Nat → R)
    {C : List Bool → List Bool → R} (lo : ∀ j, 0 ≤ a j)
    (hi : ∀ j, a j ≤ f.q ((305026 / 843779) ^ ((j+1)/2)))
    (h : Cylinders f a 34 C) : False :=
  exclude34 f a lo hi h

#print p
#print Cylinders
#check exclude34
#print axioms target34
#print axioms cylinderSound
#print axioms Fast.scanV
#print axioms Fast.resultNN
#print axioms valid34
#print axioms Fast.computed
#print axioms residual34
#print axioms accepted34
#print axioms margin34
#print axioms exclude34
end Finite28
