import Terminal
import Certificate34

namespace Finite28
open Lean.Grind

variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- No mixed cylinder law at density 305026/843779. All run and scanner inputs
to the 34-site certificate are consequences of the law. -/
theorem excludeLaw34 (f : Embed R) {C : List Bool → List Bool → R}
    (h : Law C) (density : I C [true] = f.q p) : False :=
  exclude34 f (runMass C) h.run_lo (h.run_hi f density) (h.cylinders f density 34)

#print axioms excludeLaw34
end Finite28
