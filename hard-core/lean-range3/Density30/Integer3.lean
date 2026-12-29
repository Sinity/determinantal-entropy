import Density30.Data3
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-! # All return maps at range three are nonnegative

The entries of `R * X ^ n * U` satisfy one recurrence of order seven. The first 51 terms are in a
table. In the Newton basis of Section 8 the eighth power of the shift is a positive matrix, and
eight successive starts are positive. -/

open Matrix

namespace Density30.Lower3

/-! ## The recurrence -/

def dot : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + dot l m
  | _, _ => 0

/-- Seven successive terms. -/
def window (f : ℕ → ℤ) (n : ℕ) : List ℤ :=
  [f n, f (n+1), f (n+2), f (n+3), f (n+4), f (n+5), f (n+6)]

def Rec (f : ℕ → ℤ) : Prop := ∀ n, f (n + 7) = dot q (window f n)

theorem orbit : X * U = orbit1 ∧ X * orbit1 = orbit2 ∧ X * orbit2 = orbit3 ∧ X * orbit3 = orbit4 ∧
    X * orbit4 = orbit5 ∧ X * orbit5 = orbit6 ∧ X * orbit6 = orbit7 := by decide +kernel

theorem close (i : Fin 7) (j : Fin 2) : orbit7 i j = dot q [U i j, orbit1 i j, orbit2 i j,
    orbit3 i j, orbit4 i j, orbit5 i j, orbit6 i j] := by
  have : ∀ a : Fin 7 × Fin 2, orbit7 a.1 a.2 = dot q [U a.1 a.2, orbit1 a.1 a.2, orbit2 a.1 a.2,
      orbit3 a.1 a.2, orbit4 a.1 a.2, orbit5 a.1 a.2, orbit6 a.1 a.2] := by decide +kernel
  exact this (i, j)

theorem power (n k : ℕ) {M : Matrix (Fin 7) (Fin 2) ℤ} (h : X ^ k * U = M) :
    X ^ (n + k) * U = X ^ n * M := by rw [pow_add, Matrix.mul_assoc, h]

/-- The return numbers. The gap has length `n + 1`. -/
def entry (i j : Fin 2) (n : ℕ) : ℤ := (R * X ^ n * U) i j

theorem entry_rec (i j : Fin 2) : Rec (entry i j) := by
  intro n
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := orbit
  have p1 : X ^ 1 * U = orbit1 := by rw [pow_one, o1]
  have p2 : X ^ 2 * U = orbit2 := by rw [pow_succ', Matrix.mul_assoc, p1, o2]
  have p3 : X ^ 3 * U = orbit3 := by rw [pow_succ', Matrix.mul_assoc, p2, o3]
  have p4 : X ^ 4 * U = orbit4 := by rw [pow_succ', Matrix.mul_assoc, p3, o4]
  have p5 : X ^ 5 * U = orbit5 := by rw [pow_succ', Matrix.mul_assoc, p4, o5]
  have p6 : X ^ 6 * U = orbit6 := by rw [pow_succ', Matrix.mul_assoc, p5, o6]
  have p7 : X ^ 7 * U = orbit7 := by rw [pow_succ', Matrix.mul_assoc, p6, o7]
  have e {k : ℕ} {M : Matrix (Fin 7) (Fin 2) ℤ} (h : X ^ k * U = M) : entry i j (n + k) = ∑ a, (R * X ^ n) i a * M a j := by
    rw [entry, Matrix.mul_assoc, power n k h, ← Matrix.mul_assoc, Matrix.mul_apply]
  have e0 : entry i j n = ∑ a, (R * X ^ n) i a * U a j := by rw [entry, Matrix.mul_apply]
  simp only [window, e p1, e p2, e p3, e p4, e p5, e p6, e p7, e0, dot, q, close,
    Finset.mul_sum, ← Finset.sum_add_distrib, add_zero]
  exact Finset.sum_congr rfl fun a _ => by ring

/-! ## The table -/

/-- The list continues with the values of the sequence. -/
def Agree (f : ℕ → ℤ) : ℕ → List ℤ → Prop
  | _, [] => True
  | n, a :: l => f n = a ∧ Agree f (n + 1) l

def good : List ℤ → Bool
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l =>
    a7 == dot q [a0, a1, a2, a3, a4, a5, a6] && good (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: l)
  | _ => true

theorem agree {f : ℕ → ℤ} (hf : Rec f) (l : List ℤ) : ∀ n a0 a1 a2 a3 a4 a5 a6,
    good (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l) = true →
    window f n = [a0, a1, a2, a3, a4, a5, a6] →
    Agree f n (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: l) := by
  induction l with
  | nil => intro n a0 a1 a2 a3 a4 a5 a6 _ h; simpa [window, Agree] using h
  | cons a l ih =>
    intro n a0 a1 a2 a3 a4 a5 a6 hg h
    rw [good, Bool.and_eq_true, beq_iff_eq] at hg
    have h' := h
    simp only [window, List.cons.injEq, and_true] at h'
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h'
    refine ⟨h0, ih (n + 1) a1 a2 a3 a4 a5 a6 a hg.2 ?_⟩
    have := hf n
    rw [h, ← hg.1] at this
    simp only [window, List.cons.injEq, and_true]
    exact ⟨h1, h2, h3, h4, h5, h6, this⟩

theorem Agree.get {f : ℕ → ℤ} {l : List ℤ} : ∀ {n}, Agree f n l →
    ∀ k < l.length, l[k]? = some (f (n + k)) := by
  induction l with
  | nil => intro n _ k hk; simp at hk
  | cons a l ih =>
    intro n h k hk
    cases k with
    | zero => simp [h.1]
    | succ k =>
      rw [List.getElem?_cons_succ, ih h.2 k (by simpa using hk)]
      congr 2; omega

/-! ## The Newton basis -/

def diff (t : ℤ) : List ℤ → List ℤ
  | a :: b :: l => (b - t * a) :: diff t (b :: l)
  | _ => []

def newton : List ℤ → List ℤ → List ℤ
  | t :: c, a :: l => a :: newton c (diff t (a :: l))
  | _, l => l

/-- The seven Newton coordinates of a window. -/
def Y (f : ℕ → ℤ) (n : ℕ) (i : Fin 7) : ℤ := (newton nodes (window f n)).getD i 0

theorem Y_succ {f : ℕ → ℤ} (hf : Rec f) (n : ℕ) : Y f (n + 1) = N *ᵥ Y f n := by
  have h := hf n
  simp only [window, dot, q, add_zero] at h
  funext i
  fin_cases i <;>
  · simp only [Y, window, newton, nodes, diff, N, Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
      Matrix.of_apply, Matrix.cons_val, List.getD_cons_zero, List.getD_cons_succ,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, add_assoc, Nat.reduceAdd, h]
    ring

theorem powers : N * N = N2 ∧ N2 * N2 = N4 ∧ N4 * N4 = N8 := by decide +kernel

theorem N8_nonneg (i j : Fin 7) : 0 ≤ N8 i j := by
  have : ∀ a : Fin 7 × Fin 7, 0 ≤ N8 a.1 a.2 := by decide +kernel
  exact this (i, j)

theorem Y_eight {f : ℕ → ℤ} (hf : Rec f) (n : ℕ) : Y f (n + 8) = N8 *ᵥ Y f n := by
  obtain ⟨h2, h4, h8⟩ := powers
  have two (n) : Y f (n + 2) = N2 *ᵥ Y f n := by
    rw [Y_succ hf (n + 1), Y_succ hf n, Matrix.mulVec_mulVec, h2]
  have four (n) : Y f (n + 4) = N4 *ᵥ Y f n := by
    rw [two (n + 2), two n, Matrix.mulVec_mulVec, h4]
  rw [four (n + 4), four n, Matrix.mulVec_mulVec, h8]

/-- The eight starts at 37, ..., 44 in Newton coordinates. -/
def starts (l : List ℤ) : Bool :=
  (List.range 8).all fun m => (newton nodes ((l.drop (37 + m)).take 7)).all (0 ≤ ·)

theorem nonneg {f : ℕ → ℤ} (hf : Rec f) (l : List ℤ) (hl : l.length = 51)
    (h0 : window f 0 = l.take 7) (hg : good l = true) (hp : l.all (0 ≤ ·) = true)
    (hs : starts l = true) (n : ℕ) : 0 ≤ f n := by
  have get : ∀ k < 51, l[k]? = some (f k) := by
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, r, rfl⟩ : ∃ a0 a1 a2 a3 a4 a5 a6 r,
        l = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r := by
      match l, hl with
      | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r, _ => exact ⟨_, _, _, _, _, _, _, r, rfl⟩
    have := (agree hf r 0 a0 a1 a2 a3 a4 a5 a6 hg (by simpa using h0)).get
    intro k hk
    simpa using this k (by omega)
  have small : ∀ k < 51, 0 ≤ f k := by
    intro k hk
    have := List.mem_of_getElem? (get k hk)
    simpa using List.all_eq_true.mp hp _ this
  have base : ∀ m < 8, ∀ i, 0 ≤ Y f (37 + m) i := by
    intro m hm i
    have e : (l.drop (37 + m)).take 7 = window f (37 + m) := by
      apply List.ext_getElem?
      intro k
      by_cases hk : k < 7
      · rw [List.getElem?_take_of_lt hk, List.getElem?_drop, get _ (by omega)]
        interval_cases k <;> rfl
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [window]; omega)]
    have := List.all_eq_true.mp hs m (by simpa using hm)
    rw [e] at this
    unfold Y
    rw [List.getD_eq_getElem?_getD]
    cases h : (newton nodes (window f (37 + m)))[(i : ℕ)]? with
    | none => simp
    | some a => simpa using List.all_eq_true.mp this _ (List.mem_of_getElem? h)
  have all : ∀ t, ∀ m < 8, ∀ i, 0 ≤ Y f (37 + m + 8 * t) i := by
    intro t
    induction t with
    | zero => simpa using base
    | succ t ih =>
      intro m hm i
      rw [show 37 + m + 8 * (t + 1) = 37 + m + 8 * t + 8 by ring, Y_eight hf,
        Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (N8_nonneg i j) (ih m hm j)
  by_cases hn : n < 51
  · exact small n hn
  · have := all ((n - 37) / 8) ((n - 37) % 8) (Nat.mod_lt _ (by norm_num)) 0
    rw [show 37 + (n - 37) % 8 + 8 * ((n - 37) / 8) = n by omega] at this
    exact this

/-! ## The four entries -/

theorem window_zero (i j : Fin 2) : window (entry i j) 0 =
    [(R * U) i j, (R * orbit1) i j, (R * orbit2) i j, (R * orbit3) i j, (R * orbit4) i j,
      (R * orbit5) i j, (R * orbit6) i j] := by
  obtain ⟨o1, o2, o3, o4, o5, o6, _⟩ := orbit
  simp only [window, entry, pow_succ', pow_zero, Matrix.mul_one, Matrix.mul_assoc, o1, o2, o3, o4,
    o5, o6, Nat.zero_add]

/-- The finite conditions on a table. -/
def Accept (i j : Fin 2) (l : List ℤ) : Prop :=
  l.length = 51 ∧ [(R * U) i j, (R * orbit1) i j, (R * orbit2) i j, (R * orbit3) i j,
      (R * orbit4) i j, (R * orbit5) i j, (R * orbit6) i j] = l.take 7 ∧
    good l = true ∧ l.all (0 ≤ ·) = true ∧ starts l = true

instance (i j : Fin 2) (l : List ℤ) : Decidable (Accept i j l) := by unfold Accept; infer_instance

theorem Accept.nonneg {i j : Fin 2} {l : List ℤ} (h : Accept i j l) (n : ℕ) : 0 ≤ entry i j n :=
  Lower3.nonneg (entry_rec i j) l h.1 ((window_zero i j).trans h.2.1) h.2.2.1 h.2.2.2.1 h.2.2.2.2 n

theorem accept00 : Accept 0 0 table00 := by decide +kernel
theorem accept01 : Accept 0 1 table01 := by decide +kernel
theorem accept10 : Accept 1 0 table10 := by decide +kernel
theorem accept11 : Accept 1 1 table11 := by decide +kernel

/-- All return maps are nonnegative. -/
theorem entry_nonneg (i j : Fin 2) (n : ℕ) : 0 ≤ (R * X ^ n * U) i j :=
  match i, j with
  | 0, 0 => accept00.nonneg n
  | 0, 1 => accept01.nonneg n
  | 1, 0 => accept10.nonneg n
  | 1, 1 => accept11.nonneg n

end Density30.Lower3
