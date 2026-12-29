import Law

namespace Finite28
open Lean.Grind
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

/-- Product of retention factors over required sites only. -/
def retain (t : R) : List Bool → R
  | [] => 1
  | false :: v => retain t v
  | true :: v => t * retain t v

theorem retain_append (t : R) (u v : List Bool) :
    retain t (u ++ v) = retain t u * retain t v := by
  induction u with
  | nil => simp only [List.nil_append, retain]; grind
  | cons b u ih => cases b <;> simp only [List.cons_append, retain, ih] <;> grind

/-- Sum over input suffixes. An output zero can come from an input
zero or a discarded one. An output one requires a retained one. -/
def transition (t : R) (g : List Bool → R) : List Bool → R
  | [] => g []
  | false :: w => transition t (fun s => g (false :: s)) w +
      (1 - t) * transition t (fun s => g (true :: s)) w
  | true :: w => t * transition t (fun s => g (true :: s)) w

theorem transition_add (t : R) (g k : List Bool → R) (w : List Bool) :
    transition t (fun s => g s + k s) w = transition t g w + transition t k w := by
  induction w generalizing g k with
  | nil => rfl
  | cons b w ih =>
    have a := ih (fun s => g (false :: s)) (fun s => k (false :: s))
    have d := ih (fun s => g (true :: s)) (fun s => k (true :: s))
    cases b <;> simp only [transition, a, d] <;> grind

def thin (t : R) (C : List Bool → List Bool → R) (v w : List Bool) : R :=
  retain t v * transition t (C v) w

theorem thin_I (t : R) (C : List Bool → List Bool → R) (v : List Bool) :
    I (thin t C) v = retain t v * I C v := rfl

theorem thin_density (t : R) (C : List Bool → List Bool → R) :
    I (thin t C) [true] = t * I C [true] := by
  simp only [thin_I, retain]; grind

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
  {C : List Bool → List Bool → R} {t : R}

theorem retain_nonneg (ht : 0 ≤ t) (v : List Bool) : 0 ≤ retain t v := by
  induction v with
  | nil => rw [retain]; grind
  | cons b v ih =>
    cases b
    · exact ih
    · exact OrderedRing.mul_nonneg ht ih

theorem transition_nonneg (ht : 0 ≤ t) (hu : t ≤ 1) (g : List Bool → R)
    (hg : ∀ s, 0 ≤ g s) (w : List Bool) : 0 ≤ transition t g w := by
  induction w generalizing g with
  | nil => exact hg []
  | cons b w ih =>
    have d := ih (fun s => g (true :: s)) (fun s => hg _)
    cases b
    · have a := ih (fun s => g (false :: s)) (fun s => hg _)
      have := OrderedRing.mul_nonneg (show 0 ≤ 1 - t by grind) d
      rw [transition]; grind
    · exact OrderedRing.mul_nonneg ht d

theorem Law.thin (h : Law C) (ht : 0 ≤ t) (hu : t ≤ 1) : Law (Finite28.thin t C) where
  nonneg v w := OrderedRing.mul_nonneg (retain_nonneg ht v)
    (transition_nonneg ht hu (C v) (h.nonneg v) w)
  one v w := by
    have e : (fun s => C v (true :: s)) = C (v ++ [true]) := funext (h.one v)
    simp only [Finite28.thin, transition, e, retain_append, retain]; grind
  split v w := by
    have e : (fun s => C v (false :: s) + C v (true :: s)) = C (v ++ [false]) :=
      funext (h.split v)
    have a := transition_add t (fun s => C v (false :: s)) (fun s => C v (true :: s)) w
    rw [e] at a
    simp only [Finite28.thin, transition, retain_append, retain]; grind
  norm := by rw [thin_I, h.norm, retain]; grind
  initial v := by rw [thin_I, thin_I, h.initial, retain]
  final v := by rw [thin_I, thin_I, h.final, retain_append, retain, retain]; grind
  adjacent u v := by rw [thin_I, h.adjacent]; grind
  gap u v := by
    simp only [thin_I, h.gap, retain_append, retain]; grind
  free u v := by
    have a := OrderedRing.mul_le_mul_of_nonneg_right hu
      (h.nonneg (u ++ [true] ++ v) [])
    have b : t * I C (u ++ [true] ++ v) ≤ I C (u ++ [false] ++ v) := by
      have := h.free u v
      unfold I at *
      grind
    have := OrderedRing.mul_le_mul_of_nonneg_left b
      (OrderedRing.mul_nonneg (retain_nonneg ht u) (retain_nonneg ht v))
    simp only [thin_I, retain_append, retain]; grind

end Finite28
