import Scan
namespace Finite28.Fast
open Lean.Grind
set_option linter.unusedSectionVars false
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
variable (f : Embed R) (a : Nat → R)

theorem weightNN (k : Nat) (l : P) (h : 0 ≤ V f a l) : 0 ≤ V f a (times k l) := by
  rw [timesV]
  exact OrderedRing.mul_nonneg (f.zero ▸ f.mono Rat.natCast_nonneg) h

theorem collectNN {α : Type} (g : α → P) (l : List α)
    (h : ∀ b ∈ l, 0 ≤ V f a (g b)) : 0 ≤ V f a (collect g l) := by
  induction l with
  | nil => rw [collect,nilV]; grind
  | cons b l ih =>
    rw [collect,addV]
    have := h b (by simp)
    have := ih (fun c hc => h c (by simp [hc]))
    grind

theorem rowsNN {C : List Bool → List Bool → R} (h : Cylinders f a 34 C)
    (l : List (List Bool × Nat)) (ok : ∀ b ∈ l, b.1.length = 34) :
    0 ≤ V f a (rows l) := by
  induction l with
  | nil => rw [rows,nilV]; grind
  | cons b l ih =>
    obtain ⟨w,k⟩ := b
    have len : w.length = 34 := ok (w,k) (by simp)
    have nn := h.nonneg w len
    rw [finiteIE f a h [] w (by simpa using len)] at nn
    change 0 ≤ mass f (monomial a) w {} at nn
    have eq := scanV f a w {}
    have e : factor f a {} = 1 := by
      change f.q (p^0)*1 = 1
      rw [show p^0 = 1 by decide +kernel,f.one]
      grind
    rw [e,len] at eq
    have pos : (0:Rat) ≤ 843779^35 := by decide +kernel
    have m := OrderedRing.mul_nonneg (f.zero ▸ f.mono pos) nn
    have v : 0 ≤ V f a (scan w 0 false) := by
      change 1 * V f a (scan w 0 false) = f.q (843779^35) * mass f (monomial a) w {} at eq
      grind
    have := weightNN f a k _ v
    have := ih (fun c hc => ok c (by simp [hc]))
    rw [rows,addV]
    grind

theorem resultNN {C : List Bool → List Bool → R} (h : Cylinders f a 34 C)
    (gs : List (List (List Bool × Nat))) (bs : List (P × Nat))
    (ok : ∀ b ∈ gs.flatten, b.1.length = 34) :
    0 ≤ V f a (result (collect id (gs.map rows)) (squares bs)) := by
  have hw : 0 ≤ V f a (collect rows gs) := by
    apply collectNN
    intro l hl
    exact rowsNN f a h l (fun b hb => ok b (List.mem_flatten.mpr ⟨l,hl,hb⟩))
  rw [collectV] at hw
  have hs : 0 ≤ V f a (squares bs) := by
    unfold squares
    apply collectNN
    intro b _
    apply weightNN
    rw [squareV]
    have pos : 0 ≤ V f a b.1 ^ 2 := OrderedRing.sq_nonneg
    grind
  have := weightNN f a (10^32) _ hw
  have := weightNN f a (843779^35) _ hs
  rw [result,addV]
  grind
end Finite28.Fast
