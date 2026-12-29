import Std

namespace Finite28
set_option linter.unusedSectionVars false
abbrev Shape := List Nat
abbrev Poly := List (Shape × Rat)
def p : Rat := 305026 / 843779

-- Sorted inputs improve cancellation. Soundness needs no sorting invariant.
def combine : Nat → Poly → Poly → Poly
  | 0, a, b => a ++ b
  | _+1, [], b => b
  | _+1, a, [] => a
  | n+1, (t,c)::a, (u,d)::b =>
    if t = u then (t,c+d) :: combine n a b
    else if compare t u == .lt then (t,c) :: combine n a ((u,d)::b)
    else (u,d) :: combine n ((t,c)::a) b

def plus (a b : Poly) := combine (a.length + b.length) a b

open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

structure Embed (R : Type) [CommRing R] [LE R] [LT R] where
  q : Rat → R
  zero : q 0 = 0
  one : q 1 = 1
  add : ∀ a b, q (a+b) = q a + q b
  mul : ∀ a b, q (a*b) = q a * q b
  mono : ∀ {a b}, a ≤ b → q a ≤ q b
  neg : ∀ {a}, a < 0 → q a < 0

variable (f : Embed R) (X : Shape → R)
def val : Poly → R
  | [] => 0
  | (t,c)::l => f.q c * X t + val l

theorem val_append (a b : Poly) : val f X (a++b) = val f X a + val f X b := by
  induction a with
  | nil => simp [val]; grind
  | cons h t ih => cases h; simp only [List.cons_append,val,ih]; grind

theorem val_combine (n : Nat) (a b : Poly) :
    val f X (combine n a b) = val f X a + val f X b := by
  induction n generalizing a b with
  | zero => exact val_append f X a b
  | succ n ih =>
    match a,b with
    | [], b => simp only [combine,val]; grind
    | (t,c)::a, [] => simp only [combine,val]; grind
    | (t,c)::a, (u,d)::b =>
      simp only [combine]
      split
      · subst u; simp only [val,ih,f.add]; grind
      · split <;> simp only [val,ih] <;> grind

theorem val_plus (a b : Poly) : val f X (plus a b) = val f X a + val f X b :=
  val_combine f X _ a b

def cap (t : Shape) : Rat := p ^ (t.map fun j => (j+1)/2).sum

def charge (t : Shape) (c : Rat) : Rat :=
  if t = [] then c else if 0 ≤ c then c * cap t else 0

def upper : Poly → Rat
  | [] => 0
  | (t,c)::l => charge t c + upper l

structure Box (f : Embed R) (X : Shape → R) : Prop where
  unit : X [] = 1
  lo : ∀ t, 0 ≤ X t
  hi : ∀ t, X t ≤ f.q (cap t)

theorem major (h : Box f X) (l : Poly) : val f X l ≤ f.q (upper l) := by
  induction l with
  | nil => simp only [val,upper,f.zero]; grind
  | cons a l ih =>
    obtain ⟨t,c⟩ := a
    have hc : f.q c * X t ≤ f.q (charge t c) := by
      unfold charge
      split
      · subst t; rw [h.unit]; grind
      · split
        · rename_i e
          rw [f.mul]
          exact OrderedRing.mul_le_mul_of_nonneg_left (h.hi t) (f.zero ▸ f.mono e)
        · rename_i e
          have m := OrderedRing.mul_le_mul_of_nonpos_left (h.lo t)
            (f.zero ▸ f.mono (Rat.le_total.resolve_left e))
          rw [f.zero]
          grind
    rw [val,upper,f.add]
    grind

theorem exclude (h : Box f X) (l : Poly) (test : upper l < 0)
    (ok : 0 ≤ val f X l) : False := by
  have := major f X h l
  have := f.neg test
  grind

#print axioms exclude

def scale (c : Rat) (l : Poly) : Poly := l.map fun (t,d) => (t,c*d)
theorem val_scale (c : Rat) (l : Poly) : val f X (scale c l) = f.q c * val f X l := by
  induction l with
  | nil => simp only [scale,List.map_nil,val]; grind
  | cons a l ih =>
    cases a
    unfold scale at *
    simp only [List.map_cons,val,f.mul,ih]
    grind

-- A pending component ends after two holes or at the right boundary.
structure State where
  closed : Shape := []
  singles : Nat := 0
  run : Nat := 0
  last : Bool := false

def finish (s : State) : State :=
  match s.run with
  | 0 => s
  | 1 => {closed := s.closed, singles := s.singles+1}
  | j+2 => {closed := ((j+2) :: s.closed).mergeSort, singles := s.singles}

def skip (s : State) := if s.last then {s with last := false} else finish s
def takeSite (s : State) := {s with last := true, run := s.run+1}

-- true requires selection. An optional selection reverses the sign.
def word : List Bool → State → Poly
  | [], s => [((finish s).closed,p ^ (finish s).singles)]
  | true::w, s => if s.last then [] else word w (takeSite s)
  | false::w, s => if s.last then word w (skip s)
      else plus (word w (skip s)) (scale (-1) (word w (takeSite s)))

def mass : List Bool → State → R
  | [], s => f.q (p ^ (finish s).singles) * X (finish s).closed
  | true::w, s => if s.last then 0 else mass w (takeSite s)
  | false::w, s => if s.last then mass w (skip s)
      else mass w (skip s) - mass w (takeSite s)

theorem val_word (w : List Bool) (s : State) :
    val f X (word w s) = mass f X w s := by
  induction w generalizing s with
  | nil => simp only [word,val,mass]; grind
  | cons b w ih =>
    have e : f.q (-1) + 1 = 0 := by
      rw [← f.one, ← f.add, show (-1:Rat) + 1 = 0 by grind, f.zero]
    cases b <;> cases h : s.last <;>
      simp only [word,mass,h,Bool.false_eq_true,ite_false,ite_true,val,val_plus,
        val_scale,ih] <;> grind

def total {α : Type} (row : α → Poly) : List α → Poly
  | [] => []
  | a::l => plus (row a) (total row l)

def union (t u : Shape) := (t ++ u).mergeSort
def cross (t : Shape) (b : Poly) : Poly :=
  b.map fun (u,d) => (union t u,d)
def square (b : Poly) := total (fun (t,c) => scale c (cross t b)) b

theorem val_cross (prod : ∀ t u, X (union t u) = X t * X u)
    (t : Shape) (b : Poly) : val f X (cross t b) = X t * val f X b := by
  induction b with
  | nil => simp only [cross,List.map_nil,val]; grind
  | cons a l ih =>
    cases a
    unfold cross at *
    simp only [List.map_cons,val,prod,ih]
    grind

theorem val_square (prod : ∀ t u, X (union t u) = X t * X u)
    (b : Poly) : val f X (square b) = val f X b ^ 2 := by
  suffices ∀ a : Poly, val f X (total (fun (t,c) => scale c (cross t b)) a) =
      val f X a * val f X b by
    unfold square
    rw [this b]
    grind
  intro a
  induction a with
  | nil => simp only [total,val]; grind
  | cons h l ih =>
    cases h
    rw [total,val_plus,val_scale,val_cross f X prod,ih,val]
    grind

#print axioms val_word
#print axioms val_square

-- Normalize unordered sparse inputs, including repeated columns.
def pack (b : Poly) := total (fun a => [a]) b
theorem val_pack (b : Poly) : val f X (pack b) = val f X b := by
  unfold pack
  induction b with
  | nil => rfl
  | cons h l ih =>
    cases h
    rw [total,val_plus,ih]
    simp only [val]
    grind

example : word [true,false,true] {} = [([2],1)] := by decide +kernel
example : word [true,true] {} = [] := by decide +kernel
example : word [true,false,false,true] {} = [([],p^2)] := by decide +kernel
#eval pack (square [([],1),([2],-2)])
set_option maxHeartbeats 4000000 in
example : pack (square [([],1),([2],-2)]) = [([],1),([2],-4),([2,2],4)] := by
  cbv

structure Cert where
  n : Nat
  words : List (List Bool × Nat)
  squares : List (Poly × Nat)

def admissible : List Bool → Bool
  | [] => true
  | b::w => !(b && w.headD false) && admissible w

def cost (t : Shape) := (t.map fun j => 2*j+1).sum
def fits (n : Nat) (b : Poly) := b.all fun (t,_) =>
  t.all (fun j => decide (2 ≤ j)) &&
  b.all fun (u,_) => decide (cost t + cost u ≤ n+2)

def valid (z : Cert) : Bool :=
  !z.words.isEmpty &&
  z.words.all (fun (w,k) => decide (0 < k) && w.length == z.n && admissible w) &&
  z.squares.all (fun (b,_) => fits z.n b)

def weightedWord (a : List Bool × Nat) := scale a.2 (word a.1 {})
def weightedSquare (a : Poly × Nat) :=
  scale ((a.2 : Rat) * (1 / 10^32)) (pack (square a.1))
def expand (z : Cert) :=
  plus (total weightedWord z.words) (total weightedSquare z.squares)
def check (z : Cert) := valid z && decide (upper (expand z) < 0)

theorem total_nn {α : Type} (row : α → Poly) (l : List α)
    (ok : ∀ a ∈ l, 0 ≤ val f X (row a)) : 0 ≤ val f X (total row l) := by
  induction l with
  | nil => rw [total,val]; grind
  | cons a l ih =>
    have h := ok a (by simp)
    have g := ih (fun b hb => ok b (by simp [hb]))
    rw [total,val_plus]
    grind

theorem sound (z : Cert) (accept : check z = true)
    (box : Box f X)
    (prod : ∀ t u, X (union t u) = X t * X u)
    (masses : ∀ a ∈ z.words, 0 ≤ mass f X a.1 {}) : False := by
  have neg := _root_.of_decide_eq_true (Bool.and_eq_true_iff.mp accept).2
  apply exclude f X box (expand z) neg
  have hw : 0 ≤ val f X (total weightedWord z.words) := by
    apply total_nn
    intro a ha
    rw [weightedWord,val_scale,val_word]
    exact OrderedRing.mul_nonneg (f.zero ▸ f.mono Rat.natCast_nonneg) (masses a ha)
  have hs : 0 ≤ val f X (total weightedSquare z.squares) := by
    apply total_nn
    intro a _
    rw [weightedSquare,val_scale,val_pack,val_square f X prod]
    have h : (0:Rat) ≤ 1 / 10^32 := by decide +kernel
    exact OrderedRing.mul_nonneg
      (f.zero ▸ f.mono (Rat.mul_nonneg Rat.natCast_nonneg h)) (OrderedRing.sq_nonneg)
  rw [expand,val_plus]
  grind

#print axioms sound
example : fits 7 [([2],1)] = false := by decide +kernel
example : fits 8 [([2],1)] = true := by decide +kernel
example : check ⟨2,[([false,false],1)],[]⟩ = false := by cbv
end Finite28

namespace Finite28
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
variable (f : Embed R) (a : Nat → R)

def monomial : Shape → R
  | [] => 1
  | j::t => a j * monomial t

set_option linter.unusedSectionVars false
theorem permute {s t : Shape} (h : s.Perm t) : monomial a s = monomial a t := by
  induction h with
  | nil => rfl
  | cons j h ih => rw [monomial,monomial,ih]
  | swap => simp only [monomial]; grind
  | trans _ _ ih ig => exact ih.trans ig

theorem multiply (s t : Shape) :
    monomial a (union s t) = monomial a s * monomial a t := by
  unfold union
  rw [permute a (List.mergeSort_perm _ _)]
  induction s with
  | nil => simp only [List.nil_append,monomial]; grind
  | cons j s ih => rw [List.cons_append,monomial,monomial,ih]; grind

theorem runBox (lo : ∀ j, 0 ≤ a j)
    (hi : ∀ j, a j ≤ f.q (p ^ ((j+1)/2))) : Box f (monomial a) := by
  have pos : ∀ t, 0 ≤ monomial a t := by
    intro t
    induction t with
    | nil => rw [monomial]; grind
    | cons j t ih => exact OrderedRing.mul_nonneg (lo j) ih
  refine ⟨rfl,pos,?_⟩
  intro t
  induction t with
  | nil =>
    rw [monomial,show cap [] = 1 by decide +kernel,f.one]
    grind
  | cons j t ih =>
    have step : cap (j::t) = p ^ ((j+1)/2) * cap t := by
      simp only [cap,List.map_cons,List.sum_cons,Semiring.pow_add]
    rw [monomial,step,f.mul]
    have h := OrderedRing.mul_le_mul_of_nonneg_right (hi j) (pos t)
    have nn : 0 ≤ f.q (p ^ ((j+1)/2)) := by have := lo j; have := hi j; grind
    have := OrderedRing.mul_le_mul_of_nonneg_left ih nn
    grind

theorem runSound (z : Cert) (accept : check z = true)
    (lo : ∀ j, 0 ≤ a j) (hi : ∀ j, a j ≤ f.q (p ^ ((j+1)/2)))
    (masses : ∀ r ∈ z.words, 0 ≤ mass f (monomial a) r.1 {}) : False :=
  sound f _ z accept (runBox f a lo hi) (multiply a) masses

#print axioms runSound
end Finite28

namespace Finite28
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
variable (f : Embed R) (a : Nat → R)

-- Prefix bits specify required ones only. Suffix bits specify exact outcomes.
def advance (o : Option State) (b : Bool) : Option State :=
  match o with
  | none => none
  | some s => if b then (if s.last then none else some (takeSite s))
              else some (skip s)

def readPrefix (v : List Bool) := v.foldl advance (some {})

def residual (w : List Bool) : Option State → R
  | none => 0
  | some s => mass f (monomial a) w s

def inclusion (v : List Bool) : R :=
  match readPrefix v with
  | none => 0
  | some s => f.q (p ^ (finish s).singles) * monomial a (finish s).closed

structure Cylinders (n : Nat) (C : List Bool → List Bool → R) : Prop where
  terminal : ∀ v, v.length = n → C v [] = inclusion f a v
  one : ∀ v w, v.length + w.length + 1 = n →
    C v (true::w) = C (v ++ [true]) w
  split : ∀ v w, v.length + w.length + 1 = n →
    C v (false::w) + C v (true::w) = C (v ++ [false]) w
  nonneg : ∀ w, w.length = n → 0 ≤ C [] w

variable {n : Nat} {C : List Bool → List Bool → R}

set_option linter.unusedSectionVars false
theorem finiteIE (h : Cylinders f a n C) (v w : List Bool)
    (len : v.length + w.length = n) :
    C v w = residual f a w (readPrefix v) := by
  induction w generalizing v with
  | nil =>
    rw [h.terminal v (by simpa using len)]
    unfold inclusion
    cases readPrefix v <;> rfl
  | cons b w ih =>
    simp only [List.length_cons] at len
    have l : v.length + w.length + 1 = n := by omega
    have hi (b : Bool) := ih (v ++ [b]) (by simp; omega)
    have step (b : Bool) : readPrefix (v ++ [b]) = advance (readPrefix v) b := by
      simp [readPrefix,List.foldl_append]
    have ht := (h.one v w l).trans (hi true)
    have hf := (h.split v w l).trans (hi false)
    rw [step] at ht hf
    cases e : readPrefix v with
    | none =>
      rw [e] at ht hf
      cases b <;> simp only [advance,residual] at * <;> grind
    | some s =>
      rw [e] at ht hf
      cases b <;> cases hs : s.last <;>
        simp only [advance,residual,mass,hs,Bool.false_eq_true,ite_true,ite_false] at ht hf ⊢ <;>
        grind

theorem cylinderSound (z : Cert) (accept : check z = true)
    (lo : ∀ j, 0 ≤ a j) (hi : ∀ j, a j ≤ f.q (p ^ ((j+1)/2)))
    (h : Cylinders f a z.n C) : False := by
  apply runSound f a z accept lo hi
  intro r hr
  have validZ : valid z = true := (Bool.and_eq_true_iff.mp accept).1
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp validZ).1).2
  have row := List.all_eq_true.mp all r hr
  have len : r.1.length = z.n :=
    eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp row).1).2
  have nn := h.nonneg r.1 len
  rw [finiteIE f a h [] r.1 (by simpa using len)] at nn
  exact nn

#print axioms cylinderSound
end Finite28
