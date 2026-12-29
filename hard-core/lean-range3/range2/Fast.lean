import Kernel
namespace Finite28.Fast

structure Term where
  t : Shape
  x : Nat
  y : Nat
  deriving DecidableEq
abbrev P := List Term

def cmp : Shape → Shape → Ordering
  | [], [] => .eq
  | [], _::_ => .lt
  | _::_, [] => .gt
  | a::s,b::t => if a == b then cmp s t else if a < b then .lt else .gt

def merge : Nat → P → P → P
  | 0,a,b => a ++ b
  | _+1,[],b => b
  | _+1,a,[] => a
  | n+1,a::as',b::bs =>
    match cmp a.t b.t with
    | .lt => a :: merge n as' (b::bs)
    | .gt => b :: merge n (a::as') bs
    | .eq => ⟨a.t,a.x+b.x,a.y+b.y⟩ :: merge n as' bs

def add := merge 512

def ins (j : Nat) : Shape → Shape
  | [] => [j]
  | i::t => if i ≤ j then j::i::t else i::ins j t

def close (j : Nat) (l : P) : P :=
  l.map fun a => ⟨if j < 2 then a.t else ins j a.t,
    (if j == 1 then 305026 else 843779)*a.x,(if j == 1 then 305026 else 843779)*a.y⟩

def times (k : Nat) (l : P) : P := l.map fun a => ⟨a.t,k*a.x,k*a.y⟩
def neg (l : P) : P := l.map fun a => ⟨a.t,a.y,a.x⟩

def scan : List Bool → Nat → Bool → P
  | [],j,_ => close j [⟨[],1,0⟩]
  | true::w,j,last => if last then [] else times 843779 (scan w (j+1) true)
  | false::w,j,last => if last then times 843779 (scan w j false)
    else add (close j (scan w 0 false)) (neg (times 843779 (scan w (j+1) true)))
end Finite28.Fast

namespace Finite28.Fast
def rows : List (List Bool × Nat) → P
  | [] => []
  | (w,k)::ws => add (times k (scan w 0 false)) (rows ws)

def join : Shape → Shape → Shape
  | [],u => u
  | j::t,u => ins j (join t u)

def block (a : Term) (b : P) := b.map fun d =>
  Term.mk (join a.t (join d.t [])) (a.x*d.x+a.y*d.y) (a.x*d.y+a.y*d.x)

def collect {α : Type} (g : α → P) : List α → P
  | [] => []
  | a::l => add (g a) (collect g l)

def squares := collect (fun r : P × Nat =>
  times r.2 (collect (fun a => collect (fun d => [d]) (block a r.1)) r.1))

def poly (l : P) : Poly := l.map fun a => (a.t,(a.x:Rat) - a.y)
def result (l b : P) := add (times (10^32) l) (times (843779^35) b)
end Finite28.Fast
