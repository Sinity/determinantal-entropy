import VoidProduct

/-! Independent finite Bernoulli products and resampling. -/
namespace SpectralVoid
open Lean.Grind OrderedRing Field.IsOrdered
set_option linter.unusedSectionVars false

variable {E I Ω R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

abbrev Bits (E : Type) := E → Bool
def bit (a : Bool) : R := if a then 1 else 0
def coin (p a b : R) := (1-p)*a + p*b
def varBit (p : R) := p*(1-p)
def Bias (p : E → R) := ∀ e, 0 ≤ p e ∧ p e ≤ 1

/-- Dependence only on a given list of coordinates. -/
def On {A : Type} (l : List E) (f : Bits E → A) :=
  ∀ x y, (∀ e ∈ l, x e = y e) → f x = f y

variable [DecidableEq E]

def put (x : Bits E) (e : E) (a : Bool) : Bits E :=
  fun i => if i = e then a else x i

/-- Average over independent bits on the list, setting other coordinates to false. -/
def draw (p : E → R) : List E → (Bits E → R) → R
  | [], f => f (fun _ => false)
  | e :: l, f => coin (p e) (draw p l (fun x => f (put x e false)))
                            (draw p l (fun x => f (put x e true)))

variable (p : E → R)

theorem draw_const (l : List E) (c : R) : draw p l (fun _ => c) = c := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [draw, ih, coin]; grind

theorem draw_linear (l : List E) (a b : R) (f g : Bits E → R) :
    draw p l (fun x => a * f x + b * g x) = a * draw p l f + b * draw p l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons e l ih => simp only [draw, ih, coin]; grind

theorem draw_scale (l : List E) (a : R) (f : Bits E → R) :
    draw p l (fun x => a * f x) = a * draw p l f := by
  simpa only [Semiring.zero_mul, Semiring.add_zero] using draw_linear p l a 0 f f

theorem draw_mul (l : List E) (a : R) (f : Bits E → R) :
    draw p l (fun x => f x * a) = draw p l f * a := by
  induction l generalizing f with
  | nil => rfl
  | cons e l ih => simp only [draw, ih, coin]; grind

theorem draw_sub (l : List E) (f g : Bits E → R) :
    draw p l (fun x => f x - g x) = draw p l f - draw p l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons e l ih => simp only [draw, ih, coin]; grind

theorem draw_mono (hp : Bias p) (l : List E) {f g : Bits E → R}
    (h : ∀ x, f x ≤ g x) : draw p l f ≤ draw p l g := by
  induction l generalizing f g with
  | nil => exact h _
  | cons e l ih =>
    obtain ⟨hl,hu⟩ := hp e
    have := mul_le_mul_of_nonneg_left (ih (fun x => h (put x e false)))
      (show 0 ≤ 1 - p e by grind)
    have := mul_le_mul_of_nonneg_left (ih (fun x => h (put x e true))) hl
    simp only [draw, coin]
    grind

theorem draw_split (l : List E) (e : E) (f : Bits E → R) :
    draw p (e :: l) f =
      draw p l (fun x => coin (p e) (f (put x e false)) (f (put x e true))) := by
  rw [draw]
  unfold coin
  rw [draw_linear]

theorem draw_append_mul {a b : List E} {f g : Bits E → R}
    (hf : On a f) (hg : On b g) (hab : ∀ e ∈ a, e ∉ b) :
    draw p (a ++ b) (fun x => f x * g x) = draw p a f * draw p b g := by
  induction a generalizing f with
  | nil =>
    have h : (fun x => f x * g x) = fun x => f (fun _ => false) * g x := by
      funext x
      rw [hf x (fun _ => false) (by simp)]
    rw [h, List.nil_append, draw_scale, draw]
  | cons e a ih =>
    rw [List.forall_mem_cons] at hab
    have gh (x : Bits E) (v : Bool) : g (put x e v) = g x := by
      apply hg
      intro i hi
      have : i ≠ e := by intro h; subst i; exact hab.1 hi
      simp [put, this]
    have fh (v : Bool) : On a (fun x => f (put x e v)) := by
      intro x y he
      apply hf
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · simp [put]
      · simp [put, he i hi]
    simp only [List.cons_append, draw, gh, ih (fh false) hab.2, ih (fh true) hab.2, coin]
    grind

theorem times_congr {f g : I → R} {l : List I} (h : ∀ i ∈ l, f i = g i) :
    times l f = times l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    simp only [times, h.1, ih h.2]

/-- Product factorization under a single draw on the union of disjoint lists. -/
theorem draw_times {F : I → List E} {l : List I} {sep : E → E → Prop}
    (hl : Separated sep F l) (f : I → Bits E → R) (hf : ∀ i ∈ l, On (F i) (f i)) :
    draw p (l.flatMap F) (fun x => times l (fun i => f i x)) =
    times l (fun i => draw p (F i) (f i)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [Separated, List.pairwise_cons] at hl
    rw [List.forall_mem_cons] at hf
    have hg : On (l.flatMap F) (fun x => times l (fun j => f j x)) := by
      intro x y he
      have eq : ∀ j ∈ l, f j x = f j y := fun j hj => hf.2 j hj x y
        (fun e h => he e (List.mem_flatMap.mpr ⟨j,hj,h⟩))
      exact times_congr eq
    have dis : ∀ e ∈ F i, e ∉ l.flatMap F := by
      intro e he hm
      obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hm
      exact (hl.1 j hj e he e h).1 rfl
    simp only [List.flatMap_cons, times]
    rw [draw_append_mul p hf.1 hg dis, ih hl.2 hf.2]

def splice (D x y : Bits E) : Bits E := fun e => if D e then y e else x e

/-- Resample exactly the deleted bits of x on l. -/
def post (l : List E) (D : Bits E) (f : Bits E → R) (x : Bits E) :=
  draw p l (fun y => f (splice D x y))

theorem post_agree {l : List E} {f : Bits E → R} (hf : On l f) (D x x' : Bits E)
    (h : ∀ e ∈ l, D e = false → x e = x' e) : post p l D f x = post p l D f x' := by
  unfold post
  congr 1
  funext y
  apply hf
  intro e he
  cases hd : D e <;> simp [splice, hd, h e he]

theorem splice_put (D x y : Bits E) (e : E) (a b : Bool) :
    splice D (put x e a) (put y e b) = put (splice D x y) e (if D e then b else a) := by
  funext j
  by_cases h : j = e
  · subst j; simp [splice, put]
  · simp [splice, put, h]

theorem post_cons (e : E) (l : List E) (D : Bits E) (f : Bits E → R)
    (x : Bits E) (a : Bool) :
    post p (e :: l) D f (put x e a) =
      if D e then coin (p e) (post p l D (fun y => f (put y e false)) x)
                             (post p l D (fun y => f (put y e true)) x)
      else post p l D (fun y => f (put y e a)) x := by
  unfold post
  rw [draw]
  cases h : D e <;> simp only [splice_put, h, Bool.false_eq_true, ↓reduceIte, coin] <;> grind

theorem post_nil (D : Bits E) (f : Bits E → R) :
    post p [] D f (fun _ => false) = f (fun _ => false) := by
  have h : splice D (fun _ => false) (fun _ => false) = fun _ => false := by
    funext; simp [splice]
  simp only [post, draw, h]

/-- Equality against every weight observable from the undeleted bits.
Together with post_agree this characterizes the conditional mean a.s. -/
theorem conditional (l : List E) (D : Bits E) (f g : Bits E → R)
    (hg : ∀ x y, (∀ e ∈ l, D e = false → x e = y e) → g x = g y) :
    draw p l (fun x => g x * post p l D f x) = draw p l (fun x => g x * f x) := by
  induction l generalizing f g with
  | nil => simp only [draw, post_nil]
  | cons e l ih =>
    have step (a : Bool) := ih (fun x => f (put x e a)) (fun x => g (put x e a)) (by
      intro x y he
      apply hg
      intro i hi hd
      rcases List.mem_cons.mp hi with rfl | hi
      · simp [put]
      · simp [put, he i hi hd])
    rw [draw, draw, ← step false, ← step true]
    cases hd : D e with
    | false => simp only [post_cons, hd, Bool.false_eq_true, ↓reduceIte]
    | true =>
      have free (x : Bits E) : g (put x e true) = g (put x e false) := by
        apply hg
        intro i _ h
        have hn : i ≠ e := by intro he; subst i; simp [hd] at h
        simp [put, hn]
      have cm (a b c : R) : c * coin (p e) a b = coin (p e) (c * a) (c * b) := by
        unfold coin; grind
      have lin (u v : Bits E → R) :
          draw p l (fun x => coin (p e) (u x) (v x)) =
          coin (p e) (draw p l u) (draw p l v) := draw_linear p l _ _ u v
      simp only [post_cons, hd, ↓reduceIte, free, cm, lin]
      unfold coin
      grind

end SpectralVoid
