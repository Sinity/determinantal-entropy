import Fast
namespace Finite28.Fast
open Lean.Grind
set_option linter.unusedSectionVars false
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
variable (f : Embed R) (a : Nat → R)

def V (l : P) := val f (monomial a) (poly l)
theorem nilV : V f a [] = 0 := rfl
theorem consV (b : Term) (l : P) : V f a (b::l) =
    (f.q b.x - f.q b.y) * monomial a b.t + V f a l := by
  have e : f.q ((b.x:Rat)-b.y) + f.q b.y = f.q b.x := by
    rw [← f.add, show (b.x:Rat)-b.y+b.y = b.x by grind]
  simp only [V,poly,List.map_cons,val]
  grind

theorem same {s t : Shape} (h : cmp s t = .eq) : s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [cmp]
  | cons i s ih =>
    cases t with
    | nil => simp [cmp] at h
    | cons j t =>
      simp only [cmp] at h
      split at h
      · have := ih h; grind
      · split at h <;> contradiction

theorem mergeV (n : Nat) (l r : P) :
    V f a (merge n l r) = V f a l + V f a r := by
  induction n generalizing l r with
  | zero => simp only [merge,V,poly,List.map_append,val_append]
  | succ n ih =>
    match l,r with
    | [],r => simp only [merge,nilV]; grind
    | b::l,[] => simp only [merge,nilV]; grind
    | b::l,c::r =>
      simp only [merge]
      split
      · simp only [consV,ih]; grind
      · simp only [consV,ih]; grind
      · rename_i h
        simp only [consV,ih,Rat.natCast_add,f.add,same h]
        grind

theorem addV (l r : P) : V f a (add l r) = V f a l + V f a r := mergeV f a _ _ _
theorem timesV (k : Nat) (l : P) : V f a (times k l) = f.q k * V f a l := by
  induction l with
  | nil => simp only [times,List.map_nil,nilV]; grind
  | cons b l ih =>
    unfold times at *
    simp only [List.map_cons,consV,ih,Rat.natCast_mul,f.mul]
    grind

theorem negV (l : P) : V f a (neg l) = - V f a l := by
  induction l with
  | nil => simp only [neg,List.map_nil,nilV]; grind
  | cons b l ih =>
    unfold neg at *
    simp only [List.map_cons,consV,ih]
    grind

theorem insM (j : Nat) (t : Shape) : monomial a (ins j t) = a j * monomial a t := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    rw [ins]
    split <;> simp only [monomial,ih] <;> grind

theorem joinM (t u : Shape) : monomial a (join t u) = monomial a t * monomial a u := by
  induction t with
  | nil => simp only [join,monomial]; grind
  | cons j t ih => rw [join,insM,ih,monomial]; grind

theorem blockV (b : Term) (l : P) :
    V f a (block b l) = ((f.q b.x - f.q b.y)*monomial a b.t) * V f a l := by
  induction l with
  | nil => simp only [block,List.map_nil,nilV]; grind
  | cons d l ih =>
    unfold block at *
    simp only [List.map_cons,consV,ih,Rat.natCast_add,Rat.natCast_mul,f.add,f.mul,joinM,monomial]
    grind

theorem collectV {α : Type} (g : α → P) (l : List α) :
    V f a (collect g l) = V f a (collect id (l.map g)) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons,collect,addV,id_eq,ih]

theorem packV (l : P) : V f a (collect (fun d => [d]) l) = V f a l := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [collect,addV,ih,consV,consV,nilV]; grind

theorem squareV (l r : P) :
    V f a (collect (fun b => collect (fun d => [d]) (block b r)) l) =
    V f a l * V f a r := by
  induction l with
  | nil => simp only [collect,nilV]; grind
  | cons b l ih => rw [collect,addV,packV,blockV,ih,consV]; grind
end Finite28.Fast
