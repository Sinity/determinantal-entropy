import BitProduct

/-! Division-free biased Fourier transform on finite bit products.
Use each support in the order induced by the ambient list. -/
namespace SpectralVoid
open Lean.Grind OrderedRing Field.IsOrdered
set_option linter.unusedSectionVars false

variable {E I Ω R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable [DecidableEq E] (p : E → R)

def mix (e : E) (f : Bits E → R) (x : Bits E) :=
  coin (p e) (f (put x e false)) (f (put x e true))

def slope (e : E) (f : Bits E → R) (x : Bits E) :=
  f (put x e true) - f (put x e false)

/-- Coefficient on the product of *unnormalized* centered bits. Use s.Sublist l. -/
def coef : List E → List E → (Bits E → R) → R
  | [], _, f => f (fun _ => false)
  | e :: l, s, f =>
    if e ∈ s then coef l s.tail (slope e f) else coef l s (mix p e f)

def volume (s : List E) := times s (fun e => varBit (p e))

/-- Squared Fourier coefficient in orthonormal units, without square roots. -/
def energy (l : List E) (f : Bits E → R) (s : List E) :=
  volume p s * coef p l s f ^ 2

theorem volume_nonneg (hp : Bias p) (s : List E) : 0 ≤ volume p s := by
  induction s with
  | nil => exact zero_le_one
  | cons e s ih =>
    obtain ⟨hl,hu⟩ := hp e
    exact mul_nonneg (mul_nonneg hl (show 0 ≤ 1 - p e by grind)) ih

theorem energy_nonneg (hp : Bias p) (l : List E) (f : Bits E → R) (s : List E) :
    0 ≤ energy p l f s := mul_nonneg (volume_nonneg p hp s) sq_nonneg

theorem coef_head (e : E) (l s : List E) (f : Bits E → R) :
    coef p (e :: l) (e :: s) f = coef p l s (slope e f) := by
  simp [coef]

theorem coef_skip {e : E} (l : List E) {s : List E} (f : Bits E → R) (h : e ∉ s) :
    coef p (e :: l) s f = coef p l s (mix p e f) := by
  simp [coef, h]

theorem coef_empty (l : List E) (f : Bits E → R) : coef p l [] f = draw p l f := by
  induction l generalizing f with
  | nil => rfl
  | cons e l ih => rw [coef_skip p l f (by simp), ih, draw_split]; rfl

theorem coef_zero (l s : List E) : coef p l s (fun _ => 0) = 0 := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    have h₀ : slope e (fun _ => (0:R)) = fun _ => 0 := by funext; unfold slope; grind
    have h₁ : mix p e (fun _ => 0) = fun _ => 0 := by funext; unfold mix coin; grind
    simp only [coef, h₀, h₁, ih, ite_self]

theorem square_split (a u v : R) :
    coin a (u^2) (v^2) = 1 * coin a u v ^ 2 + varBit a * (v-u)^2 := by
  unfold coin varBit
  grind

/-- Parseval, also valid for deterministic bits. -/
theorem parseval {l : List E} (hl : l.Nodup) (f : Bits E → R) :
    draw p l (fun x => f x ^ 2) = subsets l (energy p l f) := by
  induction l generalizing f with
  | nil => simp only [draw, subsets, energy, volume, times, coef, Semiring.one_mul]
  | cons e l ih =>
    rw [List.nodup_cons] at hl
    have h₀ : subsets l (energy p (e :: l) f) = subsets l (energy p l (mix p e f)) := by
      apply subsets_congr
      intro s hs
      unfold energy
      rw [coef_skip p l f (fun h => hl.1 (hs.subset h))]
    have h₁ (s : List E) :
        energy p (e :: l) f (e :: s) = varBit (p e) * energy p l (slope e f) s := by
      unfold energy volume
      rw [coef_head, times]
      grind
    rw [draw_split, subsets, h₀]
    simp only [square_split, h₁, subsets_scale]
    change draw p l (fun x => 1 * mix p e f x ^ 2 + varBit (p e) * slope e f x ^ 2) = _
    rw [draw_linear, ih hl.2, ih hl.2, Semiring.one_mul]

theorem coef_shift {l s : List E} (hs : s.Sublist l) (hn : s ≠ [])
    (f : Bits E → R) (c : R) :
    coef p l s (fun x => f x - c) = coef p l s f := by
  induction l generalizing f with
  | nil => exact False.elim (hn (List.sublist_nil.mp hs))
  | cons e l ih =>
    simp only [coef]
    split
    · have h : slope e (fun x => f x - c) = slope e f := by funext; unfold slope; grind
      rw [h]
    · rename_i h
      have ht : s.Sublist l := by
        rcases List.sublist_cons_iff.mp hs with ht|⟨t,rfl,_⟩
        · exact ht
        · simp at h
      have h' : mix p e (fun x => f x - c) = fun x => mix p e f x - c := by
        funext; unfold mix coin; grind
      rw [h', ih ht]

theorem mix_post (l : List E) (e : E) (D : Bits E) (f : Bits E → R) :
    mix p e (post p (e :: l) D f) = post p l D (mix p e f) := by
  funext x
  unfold mix
  simp only [post_cons]
  cases D e <;> simp only [Bool.false_eq_true, ↓reduceIte, coin, post, draw_linear] <;> grind

theorem slope_post (l : List E) (e : E) (D : Bits E) (f : Bits E → R) :
    slope e (post p (e :: l) D f) =
    if D e then (fun _ => 0) else post p l D (slope e f) := by
  funext x
  unfold slope
  simp only [post_cons]
  cases D e <;> simp only [Bool.false_eq_true, ↓reduceIte, post, draw_sub] <;> grind

/-- Projection kills precisely the terms meeting the resampled set. -/
theorem coef_post {l s : List E} (hl : l.Nodup) (hs : s.Sublist l)
    (D : Bits E) (f : Bits E → R) :
    coef p l s (post p l D f) = coef p l s f * miss D s := by
  induction l generalizing s f with
  | nil =>
    obtain rfl := List.sublist_nil.mp hs
    simp only [coef, post_nil, miss, List.any_nil, Bool.false_eq_true, ↓reduceIte, Semiring.mul_one]
  | cons e l ih =>
    rw [List.nodup_cons] at hl
    rcases List.sublist_cons_iff.mp hs with ht|⟨t,rfl,ht⟩
    · have hn : e ∉ s := fun h => hl.1 (ht.subset h)
      rw [coef_skip p l _ hn, coef_skip p l f hn, mix_post, ih hl.2 ht]
    · rw [coef_head, coef_head, slope_post]
      cases hd : D e
      · simp only [Bool.false_eq_true, ↓reduceIte, ih hl.2 ht, miss, List.any_cons, hd,
          Bool.false_or]
      · simp only [↓reduceIte, coef_zero, miss, List.any_cons, hd, Bool.true_or,
          Semiring.mul_zero]

/-- Nonconstant spectral mass, with the empty summand set to zero. -/
def nonemptyEnergy (l : List E) (f : Bits E → R) (s : List E) :=
  if s = [] then 0 else energy p l f s

theorem post_mean {l : List E} (hl : l.Nodup) (D : Bits E) (f : Bits E → R) :
    draw p l (post p l D f) = draw p l f := by
  simpa only [coef_empty, miss, List.any_nil, Bool.false_eq_true, ↓reduceIte,
    Semiring.mul_one] using coef_post p hl (List.nil_sublist _) D f

/-- The fixed-deletion orthogonality identity in (S). -/
theorem resampling_identity {l : List E} (hl : l.Nodup) (D : Bits E) (f : Bits E → R) :
    draw p l (fun x => (post p l D f x - draw p l f)^2) =
    subsets l (fun s => nonemptyEnergy p l f s * miss D s) := by
  rw [parseval p hl (fun x => post p l D f x - draw p l f)]
  apply subsets_congr
  intro s hs
  by_cases hn : s = []
  · subst s
    unfold energy nonemptyEnergy
    rw [coef_empty, draw_sub, draw_const, post_mean p hl]
    simp only [↓reduceIte]
    grind
  unfold energy nonemptyEnergy
  rw [coef_shift p hs hn, coef_post p hl hs, ite_eq_right hn]
  unfold energy miss
  split <;> grind

end SpectralVoid
