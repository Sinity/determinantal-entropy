import Std

/-! Five-coordinate integer arithmetic for checking a finite cone certificate.
The rows of a matrix act on column vectors. -/

namespace HardCoreTransfer.IntPanel

structure Vec where
  x : Int
  y : Int
  z : Int
  t : Int
  h : Int
  deriving DecidableEq

structure Mat where
  x : Vec
  y : Vec
  z : Vec
  t : Vec
  h : Vec

def Vec.get (v : Vec) (k : Fin 5) : Int :=
  match k.val with
  | 0 => v.x
  | 1 => v.y
  | 2 => v.z
  | 3 => v.t
  | _ => v.h

def Mat.row (A : Mat) (k : Fin 5) : Vec :=
  match k.val with
  | 0 => A.x
  | 1 => A.y
  | 2 => A.z
  | 3 => A.t
  | _ => A.h

def Vec.dot (v w : Vec) : Int :=
  v.x * w.x + v.y * w.y + v.z * w.z + v.t * w.t + v.h * w.h

def Mat.mul (A : Mat) (v : Vec) : Vec :=
  ⟨A.x.dot v, A.y.dot v, A.z.dot v, A.t.dot v, A.h.dot v⟩

theorem Mat.mul_get (A : Mat) (v : Vec) (k : Fin 5) :
    (A.mul v).get k = (A.row k).dot v := by
  obtain ⟨k, hk⟩ := k
  match k with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | _ + 5 => omega

theorem getD_mem {α : Type} {l : List α} {i : Nat} (h : i < l.length) (a : α) :
    l.getD i a ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

end HardCoreTransfer.IntPanel
