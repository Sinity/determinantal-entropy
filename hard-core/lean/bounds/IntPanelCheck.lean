import IntPanelBasic

/-!
A certificate for membership in a rational cone in dimension five.

For each choice of five generators (columns of V) we check V N = d I
and d > 0 once. For an image y only the signs of N y remain to be checked.
The first coefficient is required to be strictly positive. Neither the
determinant nor a calculation of the inverse is part of the trust base.
-/

namespace HardCoreTransfer.IntPanel

/-- Multiply a row by a matrix. -/
def Vec.times (v : Vec) (A : Mat) : Vec :=
  ⟨v.x*A.x.x + v.y*A.y.x + v.z*A.z.x + v.t*A.t.x + v.h*A.h.x,
   v.x*A.x.y + v.y*A.y.y + v.z*A.z.y + v.t*A.t.y + v.h*A.h.y,
   v.x*A.x.z + v.y*A.y.z + v.z*A.z.z + v.t*A.t.z + v.h*A.h.z,
   v.x*A.x.t + v.y*A.y.t + v.z*A.z.t + v.t*A.t.t + v.h*A.h.t,
   v.x*A.x.h + v.y*A.y.h + v.z*A.z.h + v.t*A.t.h + v.h*A.h.h⟩

theorem Vec.assoc (u : Vec) (A : Mat) (v : Vec) :
    (u.times A).dot v = u.dot (A.mul v) := by
  simp only [times, Mat.mul, dot, Int.add_mul, Int.mul_add, Int.mul_assoc]
  ac_rfl

variable {ι : Type}

/-- The first generator is fixed, the other four are selected per image. -/
def Represents (g : ι → Vec) (e : ι) (y : Vec) : Prop :=
  ∃ (d a b c s q : Int) (i j l m : ι),
    0 < d ∧ 0 < a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ s ∧ 0 ≤ q ∧
    ∀ k : Fin 5, d * y.get k =
      a * (g e).get k + (b * (g i).get k + (c * (g j).get k + (s * (g l).get k + q * (g m).get k)))

structure Frame (ι : Type) where
  i : ι
  j : ι
  l : ι
  m : ι
  d : Int
  N : Mat

def Frame.row (f : Frame ι) (g : ι → Vec) (e : ι) (k : Fin 5) : Vec :=
  ⟨(g e).get k, (g f.i).get k, (g f.j).get k, (g f.l).get k, (g f.m).get k⟩

def Frame.Valid (f : Frame ι) (g : ι → Vec) (e : ι) : Prop :=
  0 < f.d ∧
  (f.row g e 0).times f.N = ⟨f.d, 0, 0, 0, 0⟩ ∧
  (f.row g e 1).times f.N = ⟨0, f.d, 0, 0, 0⟩ ∧
  (f.row g e 2).times f.N = ⟨0, 0, f.d, 0, 0⟩ ∧
  (f.row g e 3).times f.N = ⟨0, 0, 0, f.d, 0⟩ ∧
  (f.row g e 4).times f.N = ⟨0, 0, 0, 0, f.d⟩

instance (f : Frame ι) (g : ι → Vec) (e : ι) : Decidable (f.Valid g e) := by
  unfold Frame.Valid
  infer_instance

variable {g : ι → Vec} {e : ι} {f : Frame ι}

theorem Frame.Valid.evaluate (h : f.Valid g e) (y : Vec) (k : Fin 5) :
    (f.row g e k).dot (f.N.mul y) = f.d * y.get k := by
  rw [← Vec.assoc]
  obtain ⟨_, hx, hy, hz, ht, hh⟩ := h
  obtain ⟨k, hk⟩ := k
  match k with
  | 0 => rw [show (⟨0, hk⟩ : Fin 5) = 0 from rfl, hx]; simp [Vec.dot, Vec.get]
  | 1 => rw [show (⟨1, hk⟩ : Fin 5) = 1 from rfl, hy]; simp [Vec.dot, Vec.get]
  | 2 => rw [show (⟨2, hk⟩ : Fin 5) = 2 from rfl, hz]; simp [Vec.dot, Vec.get]
  | 3 => rw [show (⟨3, hk⟩ : Fin 5) = 3 from rfl, ht]; simp [Vec.dot, Vec.get]; rfl
  | 4 => rw [show (⟨4, hk⟩ : Fin 5) = 4 from rfl, hh]; simp [Vec.dot, Vec.get]
  | _ + 5 => omega

def signs (v : Vec) : Bool :=
  decide (0 < v.x ∧ 0 ≤ v.y ∧ 0 ≤ v.z ∧ 0 ≤ v.t ∧ 0 ≤ v.h)

theorem Frame.Valid.represents (h : f.Valid g e) (y : Vec)
    (hs : signs (f.N.mul y) = true) : Represents g e y := by
  let v := f.N.mul y
  have hv : 0 < v.x ∧ 0 ≤ v.y ∧ 0 ≤ v.z ∧ 0 ≤ v.t ∧ 0 ≤ v.h := of_decide_eq_true hs
  obtain ⟨ha, hb, hc, ht, hh⟩ := hv
  refine ⟨f.d, v.x, v.y, v.z, v.t, v.h, f.i, f.j, f.l, f.m, h.1, ha, hb, hc, ht, hh, ?_⟩
  intro k
  rw [← h.evaluate y k]
  simp only [v, row, Vec.dot, Int.add_assoc, Int.mul_comm]

/-- Every frame used in a row carries its own checked inverse. -/
abbrev Basis (g : ι → Vec) (e : ι) := {f : Frame ι // f.Valid g e}

/-- Read exactly one frame per input vector, rejecting either kind of
length mismatch. The same frame may be reused any number of times. -/
def check (D : Mat) : List Vec → List (Basis g e) → Bool
  | [], [] => true
  | v :: vs, b :: bs => signs (b.val.N.mul (D.mul v)) && check D vs bs
  | _, _ => false

theorem check_sound {D : Mat} {vs : List Vec} {bs : List (Basis g e)}
    (h : check D vs bs = true) : ∀ v ∈ vs, Represents g e (D.mul v) := by
  induction vs generalizing bs with
  | nil => simp
  | cons v vs ih =>
    cases bs with
    | nil => simp [check] at h
    | cons b bs =>
      rw [check, Bool.and_eq_true] at h
      exact List.forall_mem_cons.mpr ⟨b.property.represents _ h.1, ih h.2⟩

/-- Extra sign test from the direct witness. For T₃ only the e-coordinate
is nonzero. For every other tested row all coordinates are positive. -/
def shapeOK (onlyE : Bool) (v : Vec) : Bool :=
  if onlyE then decide (0 < v.x ∧ v.y = 0 ∧ v.z = 0 ∧ v.t = 0 ∧ v.h = 0)
  else decide (0 < v.x ∧ 0 < v.y ∧ 0 < v.z ∧ 0 < v.t ∧ 0 < v.h)

def pattern (onlyE : Bool) (D : Mat) : List Vec → List (Basis g e) → Bool
  | [], [] => true
  | v :: vs, b :: bs => shapeOK onlyE (b.val.N.mul (D.mul v)) && pattern onlyE D vs bs
  | _, _ => false

end HardCoreTransfer.IntPanel
