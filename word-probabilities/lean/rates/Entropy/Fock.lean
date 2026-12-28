import Entropy.Flip
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Tactic

/-! Creation and annihilation operators on functions of n bits, defined one site at a time.
    Annihilation by a vector of length at most c shrinks mass on every increasing family. -/
noncomputable section
namespace Entropy
open Finset
open scoped ComplexConjugate

abbrev Fock (n : ℕ) := (Fin n → Bool) → ℂ

section basic
variable {n : ℕ}

def part (b : Bool) (ψ : Fock (n+1)) : Fock n := fun y => ψ (Fin.cons b y)
def join (φ ψ : Fock n) : Fock (n+1) := fun x => if x 0 then ψ (Fin.tail x) else φ (Fin.tail x)

@[simp] lemma part_false_join (φ ψ : Fock n) : part false (join φ ψ) = φ := by
  funext y; simp [part, join]
@[simp] lemma part_true_join (φ ψ : Fock n) : part true (join φ ψ) = ψ := by
  funext y; simp [part, join]

lemma fock_ext {φ ψ : Fock (n+1)} (h0 : part false φ = part false ψ)
    (h1 : part true φ = part true ψ) : φ = ψ := by
  funext x
  rw [← Fin.cons_self_tail x]
  cases x 0
  · exact congrFun h0 (Fin.tail x)
  · exact congrFun h1 (Fin.tail x)

lemma sum_bits {M : Type*} [AddCommMonoid M] (f : (Fin (n+1) → Bool) → M) :
    ∑ x, f x = ∑ y, f (Fin.cons false y) + ∑ y, f (Fin.cons true y) := by
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  rfl

def nrm (ψ : Fock n) : ℝ := ∑ x, ‖ψ x‖ ^ 2
def ip (φ ψ : Fock n) : ℂ := ∑ x, conj (φ x) * ψ x
def dot (u v : Fin n → ℂ) : ℂ := ∑ i, conj (u i) * v i
def len (v : Fin n → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

lemma nrm_nonneg (ψ : Fock n) : 0 ≤ nrm ψ := sum_nonneg fun _ _ => by positivity
lemma len_nonneg (v : Fin n → ℂ) : 0 ≤ len v := sum_nonneg fun _ _ => by positivity
lemma nrm_succ (ψ : Fock (n+1)) : nrm ψ = nrm (part false ψ) + nrm (part true ψ) := sum_bits _
lemma ip_succ (φ ψ : Fock (n+1)) :
    ip φ ψ = ip (part false φ) (part false ψ) + ip (part true φ) (part true ψ) := sum_bits _
lemma dot_succ (u v : Fin (n+1) → ℂ) :
    dot u v = conj (u 0) * v 0 + dot (Fin.tail u) (Fin.tail v) := Fin.sum_univ_succ _
lemma len_succ (v : Fin (n+1) → ℂ) : len v = ‖v 0‖ ^ 2 + len (Fin.tail v) := Fin.sum_univ_succ _
lemma ip_self (ψ : Fock n) : ip ψ ψ = (nrm ψ : ℂ) := by
  simp only [ip, nrm, Complex.ofReal_sum, Complex.ofReal_pow]
  exact sum_congr rfl fun x _ => Complex.conj_mul' _
lemma dot_self (v : Fin n → ℂ) : dot v v = (len v : ℂ) := by
  simp only [dot, len, Complex.ofReal_sum, Complex.ofReal_pow]
  exact sum_congr rfl fun x _ => Complex.conj_mul' _
lemma nrm_eq_zero {ψ : Fock n} (h : nrm ψ = 0) : ψ = 0 := by
  funext x
  have := (sum_eq_zero_iff_of_nonneg fun x _ => by positivity).mp h x (mem_univ x)
  simpa using this
lemma len_eq_zero {v : Fin n → ℂ} (h : len v = 0) : v = 0 := by
  funext x
  have := (sum_eq_zero_iff_of_nonneg fun x _ => by positivity).mp h x (mem_univ x)
  simpa using this

end basic

/-- Annihilation, conjugate linear in the vector. -/
def an : ∀ {n : ℕ}, (Fin n → ℂ) → Fock n → Fock n
  | 0, _, _ => 0
  | _+1, v, ψ => join (conj (v 0) • part true ψ + an (Fin.tail v) (part false ψ))
      (-an (Fin.tail v) (part true ψ))

/-- Creation. -/
def cr : ∀ {n : ℕ}, (Fin n → ℂ) → Fock n → Fock n
  | 0, _, _ => 0
  | _+1, v, ψ => join (cr (Fin.tail v) (part false ψ))
      (v 0 • part false ψ - cr (Fin.tail v) (part true ψ))

section relations
variable {n : ℕ}

lemma part_add (b) (φ ψ : Fock (n+1)) : part b (φ + ψ) = part b φ + part b ψ := rfl
lemma part_smul (b) (c : ℂ) (ψ : Fock (n+1)) : part b (c • ψ) = c • part b ψ := rfl
lemma part_neg (b) (ψ : Fock (n+1)) : part b (-ψ) = -part b ψ := rfl
lemma part_sub (b) (φ ψ : Fock (n+1)) : part b (φ - ψ) = part b φ - part b ψ := rfl
lemma part_zero (b) : part b (0 : Fock (n+1)) = 0 := rfl
lemma tail_add (u v : Fin (n+1) → ℂ) : Fin.tail (u + v) = Fin.tail u + Fin.tail v := rfl
lemma tail_smul (c : ℂ) (v : Fin (n+1) → ℂ) : Fin.tail (c • v) = c • Fin.tail v := rfl
lemma an_false (v : Fin (n+1) → ℂ) (ψ : Fock (n+1)) : part false (an v ψ) =
    conj (v 0) • part true ψ + an (Fin.tail v) (part false ψ) := by simp [an]
lemma an_true (v : Fin (n+1) → ℂ) (ψ : Fock (n+1)) :
    part true (an v ψ) = -an (Fin.tail v) (part true ψ) := by simp [an]
lemma cr_false (v : Fin (n+1) → ℂ) (ψ : Fock (n+1)) :
    part false (cr v ψ) = cr (Fin.tail v) (part false ψ) := by simp [cr]
lemma cr_true (v : Fin (n+1) → ℂ) (ψ : Fock (n+1)) : part true (cr v ψ) =
    v 0 • part false ψ - cr (Fin.tail v) (part true ψ) := by simp [cr]

lemma an_add (v : Fin n → ℂ) (φ ψ : Fock n) : an v (φ + ψ) = an v φ + an v ψ := by
  induction n with
  | zero => simp [an]
  | succ n ih =>
    apply fock_ext <;> simp only [an_false, an_true, part_add, ih] <;> module

lemma an_smul (v : Fin n → ℂ) (c : ℂ) (ψ : Fock n) : an v (c • ψ) = c • an v ψ := by
  induction n with
  | zero => simp [an]
  | succ n ih =>
    apply fock_ext <;> simp only [an_false, an_true, part_smul, ih] <;> module

lemma cr_add (v : Fin n → ℂ) (φ ψ : Fock n) : cr v (φ + ψ) = cr v φ + cr v ψ := by
  induction n with
  | zero => simp [cr]
  | succ n ih =>
    apply fock_ext <;> simp only [cr_false, cr_true, part_add, ih] <;> module

lemma cr_smul (v : Fin n → ℂ) (c : ℂ) (ψ : Fock n) : cr v (c • ψ) = c • cr v ψ := by
  induction n with
  | zero => simp [cr]
  | succ n ih =>
    apply fock_ext <;> simp only [cr_false, cr_true, part_smul, ih] <;> module

lemma an_neg (v : Fin n → ℂ) (ψ : Fock n) : an v (-ψ) = -an v ψ := by
  simpa using an_smul v (-1) ψ
lemma cr_neg (v : Fin n → ℂ) (ψ : Fock n) : cr v (-ψ) = -cr v ψ := by
  simpa using cr_smul v (-1) ψ
lemma cr_sub (v : Fin n → ℂ) (φ ψ : Fock n) : cr v (φ - ψ) = cr v φ - cr v ψ := by
  rw [sub_eq_add_neg, cr_add, cr_neg, sub_eq_add_neg]
lemma an_sub (v : Fin n → ℂ) (φ ψ : Fock n) : an v (φ - ψ) = an v φ - an v ψ := by
  rw [sub_eq_add_neg, an_add, an_neg, sub_eq_add_neg]
lemma an_zero (v : Fin n → ℂ) : an v 0 = 0 := by simpa using an_smul v 0 0
lemma cr_zero (v : Fin n → ℂ) : cr v 0 = 0 := by simpa using cr_smul v 0 0

lemma an_vadd (u v : Fin n → ℂ) (ψ : Fock n) : an (u + v) ψ = an u ψ + an v ψ := by
  induction n with
  | zero => simp [an]
  | succ n ih =>
    apply fock_ext <;> simp only [an_false, an_true, part_add, tail_add, ih, Pi.add_apply,
      map_add] <;> module

lemma an_vsmul (c : ℂ) (v : Fin n → ℂ) (ψ : Fock n) : an (c • v) ψ = conj c • an v ψ := by
  induction n with
  | zero => simp [an]
  | succ n ih =>
    apply fock_ext <;> simp only [an_false, an_true, part_smul, tail_smul, ih, Pi.smul_apply,
      smul_eq_mul, map_mul] <;> module

lemma cr_vadd (u v : Fin n → ℂ) (ψ : Fock n) : cr (u + v) ψ = cr u ψ + cr v ψ := by
  induction n with
  | zero => simp [cr]
  | succ n ih =>
    apply fock_ext <;> simp only [cr_false, cr_true, part_add, tail_add, ih, Pi.add_apply]
      <;> module

lemma cr_vsmul (c : ℂ) (v : Fin n → ℂ) (ψ : Fock n) : cr (c • v) ψ = c • cr v ψ := by
  induction n with
  | zero => simp [cr]
  | succ n ih =>
    apply fock_ext <;> simp only [cr_false, cr_true, part_smul, tail_smul, ih, Pi.smul_apply,
      smul_eq_mul] <;> module

lemma an_v0 (ψ : Fock n) : an 0 ψ = 0 := by simpa using an_vsmul 0 0 ψ
lemma cr_v0 (ψ : Fock n) : cr 0 ψ = 0 := by simpa using cr_vsmul 0 0 ψ

/-- Canonical anticommutation. -/
theorem car (u v : Fin n → ℂ) (ψ : Fock n) : an u (cr v ψ) + cr v (an u ψ) = dot u v • ψ := by
  induction n with
  | zero => simp [an, cr, dot]
  | succ n ih =>
    have h0 := ih (Fin.tail u) (Fin.tail v) (part false ψ)
    have h1 := ih (Fin.tail u) (Fin.tail v) (part true ψ)
    have e0 := eq_sub_of_add_eq h0
    have e1 := eq_sub_of_add_eq h1
    apply fock_ext <;> simp only [an_false, an_true, cr_false, cr_true, part_add, part_smul,
      cr_add, cr_smul, cr_neg, an_sub, an_smul, dot_succ, e0, e1] <;> module

theorem cr_cr (u v : Fin n → ℂ) (ψ : Fock n) : cr u (cr v ψ) + cr v (cr u ψ) = 0 := by
  induction n with
  | zero => simp [cr]
  | succ n ih =>
    have e0 := eq_neg_of_add_eq_zero_left (ih (Fin.tail u) (Fin.tail v) (part false ψ))
    have e1 := eq_neg_of_add_eq_zero_left (ih (Fin.tail u) (Fin.tail v) (part true ψ))
    apply fock_ext <;> simp only [cr_false, cr_true, part_add, part_zero, cr_sub, cr_smul, e0, e1]
      <;> module

lemma ip_add (φ ψ χ : Fock n) : ip φ (ψ + χ) = ip φ ψ + ip φ χ := by
  simp [ip, mul_add, sum_add_distrib]
lemma ip_smul (φ ψ : Fock n) (c : ℂ) : ip φ (c • ψ) = c * ip φ ψ := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring
lemma ip_sub (φ ψ χ : Fock n) : ip φ (ψ - χ) = ip φ ψ - ip φ χ := by
  simp [ip, mul_sub, sum_sub_distrib]
lemma ip_conj (φ ψ : Fock n) : conj (ip φ ψ) = ip ψ φ := by
  simp only [ip, map_sum, map_mul, Complex.conj_conj]
  exact sum_congr rfl fun _ _ => mul_comm _ _
lemma add_ip (φ ψ χ : Fock n) : ip (φ + ψ) χ = ip φ χ + ip ψ χ := by
  simp [ip, add_mul, sum_add_distrib]
lemma neg_ip (φ ψ : Fock n) : ip (-φ) ψ = -ip φ ψ := by simp [ip]
lemma smul_ip (φ ψ : Fock n) (c : ℂ) : ip (c • φ) ψ = conj c * ip φ ψ := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_sum, map_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem adjoint (v : Fin n → ℂ) (φ ψ : Fock n) : ip φ (cr v ψ) = ip (an v φ) ψ := by
  induction n with
  | zero => simp [an, cr, ip]
  | succ n ih =>
    simp only [ip_succ, an_false, an_true, cr_false, cr_true, ip_sub, ip_smul, add_ip, smul_ip,
      neg_ip, ih, Complex.conj_conj]
    ring

theorem car_norm (v : Fin n → ℂ) (ψ : Fock n) : nrm (an v ψ) + nrm (cr v ψ) = len v * nrm ψ := by
  have h := congrArg (ip ψ) (car v v ψ)
  rw [ip_add, ip_smul, adjoint, ip_self, ip_self, dot_self, ← ip_conj, ← adjoint, ip_self] at h
  rw [Complex.conj_ofReal] at h
  have : ((nrm (cr v ψ) + nrm (an v ψ) : ℝ) : ℂ) = ((len v * nrm ψ : ℝ) : ℂ) := by
    push_cast; exact h
  linarith [Complex.ofReal_injective this]

theorem an_le (v : Fin n → ℂ) (ψ : Fock n) : nrm (an v ψ) ≤ len v * nrm ψ := by
  linarith [car_norm v ψ, nrm_nonneg (cr v ψ)]

/-- Annihilation only reads larger words. -/
lemma an_local {U : Set (Fin n → Bool)} (hU : IsUpperSet U) (v : Fin n → ℂ) {φ ψ : Fock n}
    (h : ∀ x ∈ U, φ x = ψ x) : ∀ x ∈ U, an v φ x = an v ψ x := by
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    have cons_le (b : Bool) {y z : Fin n → Bool} (e : y ≤ z) :
        (Fin.cons b y : Fin (n+1) → Bool) ≤ Fin.cons b z :=
      Fin.cons_le_cons.mpr ⟨le_rfl, e⟩
    have up (b : Bool) : IsUpperSet {y : Fin n → Bool | (Fin.cons b y : Fin (n+1) → Bool) ∈ U} :=
      fun y z e hy => hU (cons_le b e) hy
    rw [← Fin.cons_self_tail x] at hx ⊢
    cases hb : x 0
    · rw [hb] at hx
      change part false (an v φ) (Fin.tail x) = part false (an v ψ) (Fin.tail x)
      rw [an_false, an_false]
      have t : (Fin.cons true (Fin.tail x) : Fin (n+1) → Bool) ∈ U :=
        hU (Fin.cons_le_cons.mpr ⟨Bool.false_le _, le_rfl⟩) hx
      have r := ih (up false) (Fin.tail v) (φ := part false φ) (ψ := part false ψ)
        (fun y hy => h _ hy) (Fin.tail x) hx
      simp only [Pi.add_apply, Pi.smul_apply, r]
      have : part true φ (Fin.tail x) = part true ψ (Fin.tail x) := h _ t
      rw [this]
    · rw [hb] at hx
      change part true (an v φ) (Fin.tail x) = part true (an v ψ) (Fin.tail x)
      rw [an_true, an_true]
      have r := ih (up true) (Fin.tail v) (φ := part true φ) (ψ := part true ψ)
        (fun y hy => h _ hy) (Fin.tail x) hx
      simp only [Pi.neg_apply, r]

open Classical in
theorem an_upper {U : Set (Fin n → Bool)} (hU : IsUpperSet U) (v : Fin n → ℂ) (ψ : Fock n) :
    ∑ x with x ∈ U, ‖an v ψ x‖ ^ 2 ≤ len v * ∑ x with x ∈ U, ‖ψ x‖ ^ 2 := by
  let φ : Fock n := fun x => if x ∈ U then ψ x else 0
  have h := an_local hU v (φ := φ) (ψ := ψ) fun x hx => by simp [φ, hx]
  have a : ∑ x with x ∈ U, ‖an v ψ x‖ ^ 2 ≤ nrm (an v φ) := by
    rw [sum_congr rfl fun x hx => by rw [← h x (mem_filter.mp hx).2]]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have b : nrm φ = ∑ x with x ∈ U, ‖ψ x‖ ^ 2 := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ U <;> simp [φ, hx]
  rw [← b]
  exact a.trans (an_le v φ)

end relations

open Classical in
/-- Comparison on increasing families extends to nonnegative increasing functions. -/
theorem upper_mono {α : Type*} [Fintype α] [Preorder α] {D : α → ℝ}
    (h : ∀ U : Set α, IsUpperSet U → ∑ x with x ∈ U, D x ≤ 0) {φ : α → ℝ} (hφ : Monotone φ)
    (h0 : ∀ x, 0 ≤ φ x) : ∑ x, D x * φ x ≤ 0 := by
  suffices ∀ m : ℕ, ∀ φ : α → ℝ, Monotone φ → (∀ x, 0 ≤ φ x) → #{x | 0 < φ x} = m →
      ∑ x, D x * φ x ≤ 0 from this _ φ hφ h0 rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro φ hφ h0 hm
    let S : Finset α := {x | 0 < φ x}
    by_cases hS : S.Nonempty
    · obtain ⟨a, ha, hmin⟩ := exists_min_image S φ hS
      have ca : 0 < φ a := (mem_filter.mp ha).2
      let U : Set α := {x | 0 < φ x}
      have hU : IsUpperSet U := fun x y e hx => lt_of_lt_of_le (show 0 < φ x from hx) (hφ e)
      let χ (x : α) := φ x - if 0 < φ x then φ a else 0
      have c0 (x : α) : 0 ≤ χ x := by
        simp only [χ]; split_ifs with q
        · exact sub_nonneg.mpr (hmin x (mem_filter.mpr ⟨mem_univ _, q⟩))
        · simpa using h0 x
      have c1 : Monotone χ := by
        intro x y e
        by_cases q : 0 < φ x
        · have q' : 0 < φ y := lt_of_lt_of_le q (hφ e)
          simp only [χ, if_pos q, if_pos q']; linarith [hφ e]
        · have : χ x = 0 := by
            simp only [χ, if_neg q, sub_zero]; exact le_antisymm (not_lt.mp q) (h0 x)
          rw [this]; exact c0 y
      have lt : #{x | 0 < χ x} < m := by
        rw [← hm]
        refine card_lt_card ⟨fun x hx => ?_, fun hs => ?_⟩
        · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          by_contra q
          have := (mem_filter.mp hx).2
          simp only [χ, if_neg q, sub_zero] at this
          exact q this
        · have := (mem_filter.mp (hs ha)).2
          simp [χ, ca] at this
      have i := ih _ lt χ c1 c0 rfl
      have u := h U hU
      have e : ∑ x, D x * φ x = ∑ x, D x * χ x + φ a * ∑ x with x ∈ U, D x := by
        rw [sum_filter, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        by_cases q : 0 < φ x
        · simp only [χ, if_pos q, U, Set.mem_setOf_eq]; ring
        · simp only [χ, if_neg q, U, Set.mem_setOf_eq]; ring
      rw [e]
      nlinarith [mul_nonneg ca.le (neg_nonneg.mpr u)]
    · refine le_of_eq (sum_eq_zero fun x _ => ?_)
      have : ¬0 < φ x := fun q => hS ⟨x, mem_filter.mpr ⟨mem_univ _, q⟩⟩
      rw [le_antisymm (not_lt.mp this) (h0 x), mul_zero]

end Entropy
