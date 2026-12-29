import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The linear test at range three

Section 9 of the paper for `k = 3` and density `2/5`. A mask is a list of bits, where `true`
requires a mark and `false` leaves the site free. For a law the numbers `I v` satisfy `Masks`.
A weighted sum of word probabilities is expanded into products of the numbers `I` of connected
shapes. The function `scan` does this expansion with integers. -/

namespace Density30.Three

/-- The weight of the mask `v` followed by the exact word `w`, by inclusion and exclusion. -/
def word (I : List Bool → ℝ) (v : List Bool) : List Bool → ℝ
  | [] => I v
  | true :: w => word I (v ++ [true]) w
  | false :: w => word I (v ++ [false]) w - word I (v ++ [true]) w

/-- Mask probabilities of a stationary three-dependent hard-core law of density `2/5`. -/
structure Masks (I : List Bool → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ I v
  le_one : ∀ v, I v ≤ 1
  nil : I [] = 1
  first : ∀ v, I (false :: v) = I v
  last : ∀ v, I (v ++ [false]) = I v
  adjacent : ∀ u v, I (u ++ true :: true :: v) = 0
  gap : ∀ u v, I (u ++ false :: false :: false :: v) = I u * I v
  density : I [true] = 2 / 5
  word_nonneg : ∀ w, 0 ≤ word I [] w

/-! ## Shapes as numbers -/

/-- A shape, read as a binary number with the first site leading. -/
def shape (s : ℕ) : List Bool :=
  if _h : s = 0 then [] else shape (s / 2) ++ [s % 2 == 1]
decreasing_by omega

theorem shape_zero : shape 0 = [] := by rw [shape]; simp

theorem shape_even {s : ℕ} (h : s ≠ 0) : shape (2 * s) = shape s ++ [false] := by
  rw [shape, dite_eq_right (by omega), show 2 * s / 2 = s by omega,
    show 2 * s % 2 = 0 by omega]
  rfl

theorem shape_odd (s : ℕ) : shape (2 * s + 1) = shape s ++ [true] := by
  rw [shape, dite_eq_right (by omega), show (2 * s + 1) / 2 = s by omega,
    show (2 * s + 1) % 2 = 1 by omega]
  rfl

theorem shape_one : shape 1 = [true] := by
  have := shape_odd 0
  rwa [shape_zero] at this

theorem shape_mark {s : ℕ} (h : s ≠ 0) (g : ℕ) :
    shape (s * 2 ^ (g + 1) + 1) = shape s ++ List.replicate g false ++ [true] := by
  have e (g : ℕ) : shape (s * 2 ^ g) = shape s ++ List.replicate g false := by
    induction g with
    | zero => simp
    | succ g ih =>
      rw [show s * 2 ^ (g + 1) = 2 * (s * 2 ^ g) by ring, shape_even (by positivity), ih,
        List.append_assoc, List.replicate_succ']
  rw [show s * 2 ^ (g + 1) + 1 = 2 * (s * 2 ^ g) + 1 by ring, shape_odd, e]

/-! ## Collected polynomials -/

/-- A search tree of monomials. A monomial is a sorted list of shapes. The two numbers are the
sums of its positive and of its negative coefficients. -/
inductive Tree where
  | leaf : Tree
  | node : Tree → List ℕ → ℕ → ℕ → Tree → Tree
  deriving DecidableEq

/-- Lexicographic comparison: 0 for smaller, 1 for equal and 2 for greater. -/
def cmp : List ℕ → List ℕ → ℕ
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: _, [] => 2
  | a :: l, b :: m => bif Nat.beq a b then cmp l m else bif Nat.ble a b then 0 else 2

theorem eq_of_cmp {l m : List ℕ} (h : cmp l m = 1) : l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [cmp]
  | cons a l ih =>
    cases m with
    | nil => simp [cmp] at h
    | cons b m =>
      rw [cmp] at h
      cases e : Nat.beq a b with
      | true =>
        rw [e] at h
        rw [Nat.eq_of_beq_eq_true e, ih h]
      | false =>
        rw [e] at h
        cases f : Nat.ble a b <;> simp [f] at h

/-- Evaluate a tree before it is used. This only guides the kernel. -/
def Tree.force {α : Sort*} (t : Tree) (f : Tree → α) : α :=
  match t with
  | .leaf => f .leaf
  | .node l S p m r => f (.node l S p m r)

@[simp] theorem Tree.force_eq {α : Sort*} (t : Tree) (f : Tree → α) : t.force f = f t := by
  cases t <;> rfl

/-- Add `c` times a monomial, or subtract it if `n` holds. -/
def add (T : List ℕ) (n : Bool) (c : ℕ) : Tree → Tree
  | .leaf => bif n then .node .leaf T 0 c .leaf else .node .leaf T c 0 .leaf
  | .node l S p m r =>
    match cmp T S with
    | 0 => (add T n c l).force fun l => .node l S p m r
    | 1 => bif n then .node l S p (Nat.add m c) r else .node l S (Nat.add p c) m r
    | _ => (add T n c r).force fun r => .node l S p m r

/-- The signed coefficient. -/
def sign (n : Bool) (c : ℕ) : ℝ := bif n then -(c : ℝ) else c

theorem sign_not (n : Bool) (c : ℕ) : sign (!n) c = -sign n c := by cases n <;> simp [sign]

theorem sign_mul (n : Bool) (a c : ℕ) : sign n (Nat.mul a c) = a * sign n c := by
  cases n <;> simp [sign]

/-- Insert a shape into a sorted monomial. -/
def insert (s : ℕ) : List ℕ → List ℕ
  | [] => [s]
  | a :: T => bif Nat.ble s a then s :: a :: T else a :: insert s T

variable (I : List Bool → ℝ)

/-- The product of the shape probabilities. -/
def mono (T : List ℕ) : ℝ := (T.map fun s => I (shape s)).prod

theorem mono_insert (s : ℕ) (T : List ℕ) : mono I (insert s T) = I (shape s) * mono I T := by
  induction T with
  | nil => simp [insert, mono]
  | cons a T ih =>
    unfold mono at *
    rw [insert]
    cases Nat.ble s a
    · simp only [Bool.cond_false, List.map_cons, List.prod_cons, ih]; ring
    · simp only [Bool.cond_true, List.map_cons, List.prod_cons]

def Tree.eval : Tree → ℝ
  | .leaf => 0
  | .node l T p m r => l.eval + ((p : ℝ) - m) * mono I T + r.eval

theorem eval_add (T : List ℕ) (n : Bool) (c : ℕ) (t : Tree) :
    (add T n c t).eval I = t.eval I + sign n c * mono I T := by
  induction t with
  | leaf => cases n <;> simp [add, Tree.eval, sign]
  | node l S p m r hl hr =>
    rw [add]
    split
    · simp only [Tree.force_eq, Tree.eval, hl]; ring
    · rename_i h
      rw [eq_of_cmp h]
      cases n <;> simp only [sign, Bool.cond_false, Bool.cond_true, Tree.eval, Nat.add_eq,
        Nat.cast_add] <;> ring
    · simp only [Tree.force_eq, Tree.eval, hr]; ring

/-- The constant plus all positive coefficients. -/
def Tree.cap : Tree → ℤ
  | .leaf => 0
  | .node l [] p m r => l.cap + (p - m) + r.cap
  | .node l (_ :: _) p m r => l.cap + max (p - m : ℤ) 0 + r.cap

variable {I}

theorem eval_le_cap (h : Masks I) (t : Tree) : t.eval I ≤ t.cap := by
  have bounds (T : List ℕ) : 0 ≤ mono I T ∧ mono I T ≤ 1 := by
    induction T with
    | nil => simp [mono]
    | cons a T ih =>
      unfold mono at *
      rw [List.map_cons, List.prod_cons]
      exact ⟨mul_nonneg (h.nonneg _) ih.1, by nlinarith [h.le_one (shape a), h.nonneg (shape a), ih.1, ih.2]⟩
  induction t with
  | leaf => simp [Tree.eval, Tree.cap]
  | node l T p m r hl hr =>
    cases T with
    | nil => simp only [Tree.eval, Tree.cap, mono]; push_cast; simp; linarith
    | cons a T =>
      simp only [Tree.eval, Tree.cap]
      push_cast
      have b := bounds (a :: T)
      have : ((p : ℝ) - m) * mono I (a :: T) ≤ max ((p : ℝ) - m) 0 :=
        calc ((p : ℝ) - m) * mono I (a :: T) ≤ max ((p : ℝ) - m) 0 * mono I (a :: T) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) b.1
          _ ≤ max ((p : ℝ) - m) 0 * 1 := mul_le_mul_of_nonneg_left b.2 (le_max_right _ _)
          _ = _ := mul_one _
      linarith

/-! ## The expansion

The state is the monomial `T` of the closed components, the pending component `s` (zero if there
is none) and the number `g` of free sites after its last mark. Every site and the end multiply
the coefficient by five, except that closing a component with one site multiplies it by two. -/

def scan : List Bool → List ℕ → ℕ → ℕ → Bool → ℕ → Tree → Tree
  | [], T, s, _, n, c, t =>
    bif Nat.beq s 0 then add T n (Nat.mul 5 c) t
    else bif Nat.beq s 1 then add T n (Nat.mul 2 c) t
    else add (insert s T) n (Nat.mul 5 c) t
  | true :: w, T, s, g, n, c, t =>
    bif Nat.beq s 0 then scan w T 1 0 n (Nat.mul 5 c) t
    else bif Nat.beq g 0 then t
    else scan w T (s * 2 ^ (g + 1) + 1) 0 n (Nat.mul 5 c) t
  | false :: w, T, s, g, n, c, t =>
    Tree.force (bif Nat.beq s 0 then scan w T 1 0 (!n) (Nat.mul 5 c) t
      else bif Nat.beq g 0 then t
      else scan w T (s * 2 ^ (g + 1) + 1) 0 (!n) (Nat.mul 5 c) t) fun t' =>
    bif Nat.beq s 0 then scan w T 0 0 n (Nat.mul 5 c) t'
    else bif Nat.beq g 2 then
      bif Nat.beq s 1 then scan w T 0 0 n (Nat.mul 2 c) t'
      else scan w (insert s T) 0 0 n (Nat.mul 5 c) t'
    else scan w T s (g + 1) n (Nat.mul 5 c) t'

/-- The mask of the pending component. -/
def pending (s g : ℕ) : List Bool := shape s ++ List.replicate g false

/-- `v` is the mask read so far and `κ` the real factor carried by the coefficient. -/
def Inv (I : List Bool → ℝ) (v : List Bool) (T : List ℕ) (s g : ℕ) (c κ : ℝ) : Prop :=
  (s = 0 → g = 0) ∧ (s ≠ 0 → s % 2 = 1) ∧ ∀ z, κ * I (v ++ z) = c * mono I T * I (pending s g ++ z)

theorem inv_mark (h : Masks I) {v T s g c κ} (H : Inv I v T s g c κ) :
    (s = 0 → Inv I (v ++ [true]) T 1 0 (5 * c) (5 * κ)) ∧
    (s ≠ 0 → g = 0 → ∀ z, κ * I (v ++ [true] ++ z) = 0) ∧
    (s ≠ 0 → Inv I (v ++ [true]) T (s * 2 ^ (g + 1) + 1) 0 (5 * c) (5 * κ)) := by
  obtain ⟨h0, h1, H⟩ := H
  refine ⟨fun hs => ⟨by simp, by simp, fun z => ?_⟩, fun hs hg z => ?_,
    fun hs => ⟨by simp, fun _ => ?_, fun z => ?_⟩⟩
  · have := H (true :: z)
    rw [hs, h0 hs, pending, shape_zero] at this
    rw [List.append_assoc, List.singleton_append, mul_assoc, this, pending, shape_one]
    simp; ring
  · have := H (true :: z)
    obtain ⟨q, hq⟩ : ∃ q, s = 2 * q + 1 := ⟨s / 2, by have := h1 hs; omega⟩
    rw [hg, pending, hq, shape_odd] at this
    rw [List.append_assoc, List.singleton_append, this]
    have z0 := h.adjacent (shape q) z
    have e : shape q ++ [true] ++ List.replicate 0 false ++ true :: z = shape q ++ true :: true :: z := by
      simp
    rw [e, z0, mul_zero]
  · rw [pow_succ, ← mul_assoc]; omega
  · have := H (true :: z)
    rw [List.append_assoc, List.singleton_append, mul_assoc, this, pending, pending, shape_mark hs]
    simp only [List.replicate_zero, List.append_nil, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append]
    ring

theorem inv_free (h : Masks I) {v T s g c κ} (H : Inv I v T s g c κ) :
    (s = 0 → Inv I (v ++ [false]) T 0 0 (5 * c) (5 * κ)) ∧
    (s = 1 → g = 2 → Inv I (v ++ [false]) T 0 0 (2 * c) (5 * κ)) ∧
    (s ≠ 0 → g = 2 → Inv I (v ++ [false]) (insert s T) 0 0 (5 * c) (5 * κ)) ∧
    (s ≠ 0 → Inv I (v ++ [false]) T s (g + 1) (5 * c) (5 * κ)) := by
  obtain ⟨h0, h1, H⟩ := H
  have close (z) (hg : g = 2) : κ * I (v ++ false :: z) = c * mono I T * (I (shape s) * I z) := by
    rw [H (false :: z), hg, pending, ← h.gap]
    simp [List.replicate]
  refine ⟨fun hs => ⟨by simp, by simp, fun z => ?_⟩, fun hs hg => ⟨by simp, by simp, fun z => ?_⟩,
    fun hs hg => ⟨by simp, by simp, fun z => ?_⟩, fun hs => ⟨by simp [hs], h1, fun z => ?_⟩⟩
  · have := H (false :: z)
    rw [hs, h0 hs, pending, shape_zero] at this
    rw [List.append_assoc, List.singleton_append, mul_assoc, this, pending, shape_zero]
    simp only [List.replicate_zero, List.append_nil, List.nil_append, h.first]
    ring
  · rw [List.append_assoc, List.singleton_append, mul_assoc, close z hg, hs, shape_one, h.density,
      pending, shape_zero]
    simp only [List.replicate_zero, List.append_nil, List.nil_append]
    ring
  · rw [List.append_assoc, List.singleton_append, mul_assoc, close z hg, mono_insert,
      pending, shape_zero]
    simp only [List.replicate_zero, List.append_nil, List.nil_append]
    ring
  · have := H (false :: z)
    rw [List.append_assoc, List.singleton_append, mul_assoc, this, pending, pending,
      List.replicate_succ']
    simp only [List.append_assoc, List.singleton_append]
    ring

theorem word_zero {v : List Bool} {κ : ℝ} (w : List Bool) (H : ∀ z, κ * I (v ++ z) = 0) :
    κ * word I v w = 0 := by
  induction w generalizing v with
  | nil => simpa [word] using H []
  | cons b w ih =>
    have e (b) : κ * word I (v ++ [b]) w = 0 := ih fun z => by simpa using H (b :: z)
    cases b
    · rw [word, mul_sub, e, e, sub_zero]
    · rw [word, e]

theorem free_tail (h : Masks I) (u : List Bool) (g : ℕ) : I (u ++ List.replicate g false) = I u := by
  induction g with
  | zero => simp
  | succ g ih => rw [List.replicate_succ', ← List.append_assoc, h.last, ih]

theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem beq_self (a : ℕ) : Nat.beq a a = true := Nat.beq_refl a

/-- The expansion is exact. -/
theorem eval_scan (h : Masks I) (w : List Bool) : ∀ {v T s g n c κ}, Inv I v T s g (sign n c) κ →
    ∀ t : Tree,
    (scan w T s g n c t).eval I = t.eval I + κ * 5 ^ (w.length + 1) * word I v w := by
  induction w with
  | nil =>
    intro v T s g n c κ H t
    have base := H.2.2 []
    rw [List.append_nil, List.append_nil, pending, free_tail h] at base
    rw [word, scan, List.length_nil]
    by_cases s0 : s = 0
    · subst s0
      rw [shape_zero, h.nil] at base
      rw [beq_self, Bool.cond_true, eval_add, sign_mul]
      push_cast; linear_combination -5 * base
    rw [beq_false s0, Bool.cond_false]
    by_cases s1 : s = 1
    · subst s1
      rw [shape_one, h.density] at base
      rw [beq_self, Bool.cond_true, eval_add, sign_mul]
      push_cast; linear_combination -5 * base
    · rw [beq_false s1, Bool.cond_false, eval_add, mono_insert, sign_mul]
      push_cast; linear_combination -5 * base
  | cons b w ih =>
    intro v T s g n c κ H t
    have marked (n κ) (H : Inv I v T s g (sign n c) κ) (t : Tree) :
        (bif Nat.beq s 0 then scan w T 1 0 n (Nat.mul 5 c) t
          else bif Nat.beq g 0 then t
          else scan w T (s * 2 ^ (g + 1) + 1) 0 n (Nat.mul 5 c) t).eval I =
        t.eval I + 5 * κ * 5 ^ (w.length + 1) * word I (v ++ [true]) w := by
      obtain ⟨m0, m1, m2⟩ := inv_mark h H
      rw [show 5 * sign n c = sign n (Nat.mul 5 c) by rw [sign_mul]; norm_num] at m0 m2
      by_cases s0 : s = 0
      · rw [s0, beq_self, Bool.cond_true]; exact ih (m0 s0) t
      rw [beq_false s0, Bool.cond_false]
      by_cases g0 : g = 0
      · rw [g0, beq_self, Bool.cond_true]
        have := word_zero w (m1 s0 g0)
        linear_combination -5 * 5 ^ (w.length + 1) * this
      · rw [beq_false g0, Bool.cond_false]; exact ih (m2 s0) t
    rw [List.length_cons]
    cases b with
    | true =>
      rw [scan, marked n κ H t, word]
      ring
    | false =>
      have neg : Inv I v T s g (sign (!n) c) (-κ) :=
        ⟨H.1, H.2.1, fun z => by
          have := H.2.2 z; rw [sign_not]; linear_combination -this⟩
      have t' := marked (!n) (-κ) neg t
      rw [scan, word, Tree.force_eq]
      revert t'
      generalize (bif Nat.beq s 0 then scan w T 1 0 (!n) (Nat.mul 5 c) t
          else bif Nat.beq g 0 then t
          else scan w T (s * 2 ^ (g + 1) + 1) 0 (!n) (Nat.mul 5 c) t) = u
      intro t'
      have finish {r : ℝ} (hr : r = u.eval I + 5 * κ * 5 ^ (w.length + 1) * word I (v ++ [false]) w) :
          r = t.eval I + κ * 5 ^ (w.length + 1 + 1) *
            (word I (v ++ [false]) w - word I (v ++ [true]) w) := by
        rw [hr, t']; ring
      obtain ⟨f0, f1, f2, f3⟩ := inv_free h H
      rw [show 5 * sign n c = sign n (Nat.mul 5 c) by rw [sign_mul]; norm_num] at f0 f2 f3
      rw [show 2 * sign n c = sign n (Nat.mul 2 c) by rw [sign_mul]; norm_num] at f1
      refine finish ?_
      by_cases s0 : s = 0
      · rw [s0, beq_self, Bool.cond_true]; exact ih (f0 s0) u
      rw [beq_false s0, Bool.cond_false]
      by_cases g2 : g = 2
      · rw [g2, beq_self, Bool.cond_true]
        by_cases s1 : s = 1
        · rw [s1, beq_self, Bool.cond_true]; exact ih (f1 s1 g2) u
        · rw [beq_false s1, Bool.cond_false]; exact ih (f2 s0 g2) u
      · rw [beq_false g2, Bool.cond_false]; exact ih (f3 s0) u

/-- Expand all weighted words into one tree. -/
def collect : List (List Bool × ℕ) → Tree → Tree
  | [], t => t
  | (w, c) :: l, t => (scan w [] 0 0 false c t).force (collect l)

theorem eval_collect (h : Masks I) (l : List (List Bool × ℕ)) (t : Tree) :
    t.eval I ≤ (collect l t).eval I := by
  induction l generalizing t with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [collect, Tree.force_eq]
    refine le_trans ?_ (ih _)
    have start : Inv I [] [] 0 0 (sign false a.2) (a.2 : ℝ) :=
      ⟨by simp, by simp, fun z => by simp [mono, pending, shape_zero, sign]⟩
    rw [eval_scan h a.1 start]
    have := h.word_nonneg a.1
    have : 0 ≤ (a.2 : ℝ) * 5 ^ (a.1.length + 1) * word I [] a.1 := by positivity
    linarith

/-- A tree with a nonnegative value for every law of density `2/5`. -/
def Valid (t : Tree) : Prop := ∀ I, Masks I → 0 ≤ t.eval I

theorem valid_leaf : Valid .leaf := fun _ _ => le_rfl

/-- One step of the computation, with the result written out. -/
theorem Valid.step {t t' : Tree} (h : Valid t) (l : List (List Bool × ℕ))
    (e : collect l t = t') : Valid t' :=
  fun I hI => e ▸ (h I hI).trans (eval_collect hI l t)

/-- A negative cap excludes every law of density `2/5`. -/
theorem Valid.no_masks {t : Tree} (h : Valid t) (hc : t.cap < 0) (I : List Bool → ℝ) : ¬ Masks I := by
  intro hI
  have a := (h I hI).trans (eval_le_cap hI t)
  have c : (t.cap : ℝ) < 0 := by exact_mod_cast hc
  linarith

end Density30.Three
