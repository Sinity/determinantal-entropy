import BiasedFourier

/-! Conversion to the p-biased normalized Fourier convention.
σ is any choice of standard deviations in the scalar field. -/
namespace SpectralVoid
open Lean.Grind OrderedRing Field.IsOrdered
set_option linter.unusedSectionVars false

variable {E I Ω R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable [DecidableEq E] (p : E → R)
variable (σ : E → R)

def character (s : List E) (x : Bits E) :=
  times s (fun e => (bit (x e) - p e) / σ e)

def hat (l : List E) (f : Bits E → R) (s : List E) :=
  draw p l (fun x => f x * character p σ s x)

theorem char_put {s : List E} {e : E} (he : e ∉ s) (x : Bits E) (a : Bool) :
    character p σ s (put x e a) = character p σ s x := by
  apply times_congr
  intro i hi
  have hn : i ≠ e := fun h => he (h ▸ hi)
  simp [put, hn]

theorem char_head {s : List E} {e : E} (he : e ∉ s) (x : Bits E) (a : Bool) :
    character p σ (e :: s) (put x e a) =
      (bit a - p e) / σ e * character p σ s x := by
  change (bit (put x e a e) - p e) / σ e * character p σ s (put x e a) = _
  rw [char_put p σ he]
  simp [put]

theorem one_bit_hat {r v : R} (h : v^2 = varBit r) (u w c : R) :
    coin r (u * ((bit false - r) / v * c)) (w * ((bit true - r) / v * c)) =
    v * ((w-u) * c) := by
  have hv : r*(1-r)*v⁻¹ = v := by
    change varBit r * v⁻¹ = v
    rw [← h]
    by_cases hn : v = 0
    · subst v; grind
    have := Field.mul_inv_cancel hn
    grind
  unfold coin
  simp only [bit, Bool.false_eq_true, ↓reduceIte, Field.div_eq_mul_inv]
  grind

theorem hat_eq (hσ : ∀ e, σ e ^ 2 = varBit (p e)) {l s : List E}
    (hl : l.Nodup) (hs : s.Sublist l) (f : Bits E → R) :
    hat p σ l f s = times s σ * coef p l s f := by
  induction l generalizing f s with
  | nil =>
    obtain rfl := List.sublist_nil.mp hs
    simp only [hat, character, draw, times, coef]
    grind
  | cons e l ih =>
    rw [List.nodup_cons] at hl
    rcases List.sublist_cons_iff.mp hs with ht|⟨t,rfl,ht⟩
    · have he : e ∉ s := fun h => hl.1 (ht.subset h)
      rw [coef_skip p l f he, ← ih hl.2 ht]
      unfold hat
      rw [draw_split]
      congr 1
      funext x
      simp only [char_put p σ he, mix, coin]
      grind
    · have he : e ∉ t := fun h => hl.1 (ht.subset h)
      rw [coef_head, times, Semiring.mul_assoc, ← ih hl.2 ht]
      unfold hat
      rw [draw_split, ← draw_scale]
      congr 1
      funext x
      simp only [char_head p σ he, one_bit_hat (hσ e), slope]

theorem hat_sq (hσ : ∀ e, σ e ^ 2 = varBit (p e)) {l s : List E}
    (hl : l.Nodup) (hs : s.Sublist l) (f : Bits E → R) :
    hat p σ l f s ^ 2 = energy p l f s := by
  have h : times s σ ^ 2 = volume p s := by
    clear hs
    induction s with
    | nil => simp only [times, volume]; grind
    | cons e s ih =>
      rw [times, CommSemiring.mul_pow, hσ, ih]
      rfl
  rw [hat_eq p σ hσ hl hs, CommSemiring.mul_pow, h]
  rfl

theorem resampling_fourier (hσ : ∀ e, σ e ^ 2 = varBit (p e)) {l : List E}
    (hl : l.Nodup) (D : Bits E) (f : Bits E → R) :
    draw p l (fun x => (post p l D f x - draw p l f)^2) =
    subsets l (fun s => (if s = [] then 0 else hat p σ l f s ^ 2) * miss D s) := by
  rw [resampling_identity p hl]
  apply subsets_congr
  intro s hs
  rw [hat_sq p σ hσ hl hs]
  rfl

/-- For nonzero standard deviations the characters are orthonormal. -/
theorem orthonormal (hσ : ∀ e, σ e ^ 2 = varBit (p e)) (hn : ∀ e, σ e ≠ 0)
    {l s t : List E} (hl : l.Nodup) (hs : s.Sublist l) (ht : t.Sublist l) :
    hat p σ l (character p σ s) t = if s = t then 1 else 0 := by
  induction l generalizing s t with
  | nil =>
    obtain rfl := List.sublist_nil.mp hs
    obtain rfl := List.sublist_nil.mp ht
    simp only [hat, character, draw, times, ↓reduceIte, Semiring.one_mul]
  | cons e l ih =>
    rw [List.nodup_cons] at hl
    have ne {u : List E} (hu : u.Sublist l) : e ∉ u := fun h => hl.1 (hu.subset h)
    unfold hat
    rw [draw_split]
    rcases List.sublist_cons_iff.mp hs with sa|⟨a,rfl,sa⟩ <;>
      rcases List.sublist_cons_iff.mp ht with tb|⟨b,rfl,tb⟩
    · rw [← ih hl.2 sa tb]
      unfold hat
      congr 1
      funext x
      simp only [char_put p σ (ne sa), char_put p σ (ne tb), coin]
      grind
    · have h : s ≠ e :: b := fun he => ne sa (by rw [he]; simp)
      rw [ite_eq_right h, ← draw_const p l 0]
      congr 1
      funext x
      simp only [char_put p σ (ne sa), char_head p σ (ne tb), one_bit_hat (hσ e)]
      grind
    · have h : e :: a ≠ t := fun he => ne tb (by rw [← he]; simp)
      rw [ite_eq_right h, ← draw_const p l 0]
      congr 1
      funext x
      simp only [char_head p σ (ne sa), char_put p σ (ne tb), coin, bit, Bool.false_eq_true,
        ↓reduceIte, Field.div_eq_mul_inv]
      grind
    · simp only [List.cons.injEq, true_and]
      rw [← ih hl.2 sa tb]
      unfold hat
      congr 1
      funext x
      simp only [char_head p σ (ne sa), char_head p σ (ne tb), one_bit_hat (hσ e)]
      simp only [
        bit, Bool.false_eq_true, ↓reduceIte, Field.div_eq_mul_inv]
      have := Field.mul_inv_cancel (hn e)
      grind

end SpectralVoid
