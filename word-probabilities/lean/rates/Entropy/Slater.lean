import Entropy.Fock
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Moments.SubGaussian

/-! States created from the vacuum. Splitting off one site gives two such states, and the
    empty branch dominates the occupied one. -/
noncomputable section
namespace Entropy
open Finset
open scoped ComplexConjugate

def vac (n : ℕ) : Fock n := fun x => if ∀ i, x i = false then 1 else 0

lemma vac_false (n : ℕ) : part false (vac (n+1)) = vac n := by
  funext y; simp [part, vac, Fin.forall_fin_succ]
lemma vac_true (n : ℕ) : part true (vac (n+1)) = 0 := by
  funext y; simp [part, vac, Fin.forall_fin_succ]

lemma an_vac {n : ℕ} (v : Fin n → ℂ) : an v (vac n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => apply fock_ext <;> simp [an_false, an_true, vac_false, vac_true, ih, an_zero, part_zero]

inductive Slater {n : ℕ} : Fock n → Prop
  | vac : Slater (vac n)
  | cr (v : Fin n → ℂ) {ψ : Fock n} : Slater ψ → Slater (cr v ψ)
  | smul (c : ℂ) {ψ : Fock n} : Slater ψ → Slater (c • ψ)

variable {n : ℕ}

lemma cr_self (v : Fin n → ℂ) (ψ : Fock n) : cr v (cr v ψ) = 0 := by
  have h := cr_cr v v ψ
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

lemma cr_comm (u v : Fin n → ℂ) (ψ : Fock n) : cr u (cr v ψ) = -cr v (cr u ψ) :=
  eq_neg_of_add_eq_zero_left (cr_cr u v ψ)

lemma cr_vsub (u v : Fin n → ℂ) (ψ : Fock n) : cr (u - v) ψ = cr u ψ - cr v ψ := by
  have : u - v = u + (-1 : ℂ) • v := by module
  rw [this, cr_vadd, cr_vsmul]; module
lemma an_vsub (u v : Fin n → ℂ) (ψ : Fock n) : an (u - v) ψ = an u ψ - an v ψ := by
  have : u - v = u + (-1 : ℂ) • v := by module
  rw [this, an_vadd, an_vsmul]; simp; module

/-- Splitting off the first site. -/
theorem Slater.split {ψ : Fock (n+1)} (h : Slater ψ) : ∃ W : Fock n, Slater W ∧
    ((part true ψ = 0 ∧ part false ψ = W) ∨
      (part true ψ = W ∧ ∃ v, part false ψ = Entropy.cr v W)) := by
  induction h with
  | vac => exact ⟨_, .vac, .inl ⟨vac_true n, vac_false n⟩⟩
  | smul c _ ih =>
    obtain ⟨W, hW, ⟨a, b⟩ | ⟨a, v, b⟩⟩ := ih
    · exact ⟨c • W, hW.smul c, .inl ⟨by rw [part_smul, a, smul_zero], by rw [part_smul, b]⟩⟩
    · exact ⟨c • W, hW.smul c, .inr ⟨by rw [part_smul, a], v, by rw [part_smul, b, cr_smul]⟩⟩
  | cr u _ ih =>
    obtain ⟨W, hW, ⟨a, b⟩ | ⟨a, v, b⟩⟩ := ih
    · by_cases h0 : u 0 = 0
      · exact ⟨_, hW.cr (Fin.tail u), .inl
          ⟨by rw [cr_true, a, b, h0, cr_zero]; simp, by rw [cr_false, b]⟩⟩
      · refine ⟨u 0 • W, hW.smul _, .inr ⟨by rw [cr_true, a, b, cr_zero, sub_zero],
          (u 0)⁻¹ • Fin.tail u, ?_⟩⟩
        rw [cr_false, b, cr_smul, cr_vsmul, smul_inv_smul₀ h0]
    · refine ⟨Entropy.cr (u 0 • v - Fin.tail u) W, hW.cr _, .inr
        ⟨by rw [cr_true, a, b, cr_vsub, cr_vsmul], ?_⟩⟩
      by_cases h0 : u 0 = 0
      · refine ⟨v, ?_⟩
        rw [cr_false, b, h0, cr_vsub, cr_vsmul, zero_smul, zero_sub, cr_neg, cr_comm]
      · refine ⟨(u 0)⁻¹ • Fin.tail u, ?_⟩
        rw [cr_false, b, cr_vsub, cr_vsmul (u 0)⁻¹, cr_sub, cr_self, sub_zero, cr_vsmul, cr_smul,
          inv_smul_smul₀ h0]

/-- Every vector splits into an absorbed part and a part orthogonal to the state. -/
theorem Slater.project {ψ : Fock n} (h : Slater ψ) (v : Fin n → ℂ) :
    ∃ p, Entropy.cr p ψ = 0 ∧ an (v - p) ψ = 0 := by
  induction h generalizing v with
  | vac => exact ⟨0, cr_v0 _, an_vac _⟩
  | smul c _ ih =>
    obtain ⟨p, a, b⟩ := ih v
    exact ⟨p, by rw [cr_smul, a, smul_zero], by rw [an_smul, b, smul_zero]⟩
  | @cr u W _ ih =>
    obtain ⟨p, a, b⟩ := ih u
    set r := u - p
    have e : Entropy.cr u W = Entropy.cr r W := by rw [cr_vsub, a, sub_zero]
    rw [e]
    by_cases h0 : len r = 0
    · have : r = 0 := len_eq_zero h0
      exact ⟨0, by rw [cr_v0], by rw [this, cr_v0, an_zero]⟩
    obtain ⟨p', a', b'⟩ := ih v
    have hr : dot r r ≠ 0 := by rw [dot_self]; exact_mod_cast h0
    let α : ℂ := conj (dot (v - p') r) / dot r r
    refine ⟨p' + α • r, ?_, ?_⟩
    · rw [cr_vadd, cr_vsmul, cr_self, cr_comm, a', cr_zero]; simp
    · have s : v - (p' + α • r) = (v - p') - α • r := by module
      have c := car (v - (p' + α • r)) r W
      have d : dot (v - (p' + α • r)) r = 0 := by
        have : dot ((v - p') - α • r) r = dot (v - p') r - conj α * dot r r := by
          simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, sub_mul,
            sum_sub_distrib, mul_sum]
          congr 1
          exact sum_congr rfl fun _ _ => by ring
        rw [s, this]
        have q : conj (dot r r) = dot r r := by rw [dot_self, Complex.conj_ofReal]
        simp only [α, map_div₀, Complex.conj_conj, q]
        rw [div_mul_cancel₀ _ hr, sub_self]
      have z : an (v - (p' + α • r)) W = 0 := by
        rw [s, an_vsub, an_vsmul, b', b, smul_zero, sub_zero]
      rwa [z, cr_zero, add_zero, d, zero_smul] at c

/-! ### Number of occupied sites -/
def occ (x : Fin n → Bool) : ℕ := ∑ i, if x i then 1 else 0
def Deg (k : ℕ) (ψ : Fock n) : Prop := ∀ x, occ x ≠ k → ψ x = 0

lemma occ_false (y : Fin n → Bool) : occ (Fin.cons false y : Fin (n+1) → Bool) = occ y := by
  unfold occ; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; simp
lemma occ_true (y : Fin n → Bool) : occ (Fin.cons true y : Fin (n+1) → Bool) = occ y + 1 := by
  unfold occ; rw [Fin.sum_univ_succ, add_comm]; simp only [Fin.cons_zero, Fin.cons_succ]; simp

lemma Deg.add {k : ℕ} {φ ψ : Fock n} (h : Deg k φ) (g : Deg k ψ) : Deg k (φ + ψ) :=
  fun x hx => by simp [h x hx, g x hx]
lemma Deg.smul {k : ℕ} {ψ : Fock n} (h : Deg k ψ) (c : ℂ) : Deg k (c • ψ) :=
  fun x hx => by simp [h x hx]

lemma Deg.cr {k : ℕ} {ψ : Fock n} (h : Deg k ψ) (v : Fin n → ℂ) :
    Deg (k+1) (Entropy.cr v ψ) := by
  induction n generalizing k with
  | zero => intro x _; rfl
  | succ n ih =>
    have h0 : Deg k (part false ψ) := fun y hy => h _ (by rwa [occ_false])
    intro x hx
    rw [← Fin.cons_self_tail x] at hx ⊢
    cases hb : x 0
    · rw [hb, occ_false] at hx
      change part false (Entropy.cr v ψ) _ = 0
      rw [cr_false]
      exact ih h0 _ _ hx
    · rw [hb, occ_true] at hx
      have hx' : occ (Fin.tail x) ≠ k := by omega
      change part true (Entropy.cr v ψ) _ = 0
      rw [cr_true]
      have a : Entropy.cr (Fin.tail v) (part true ψ) (Fin.tail x) = 0 := by
        cases k with
        | zero =>
          have : part true ψ = 0 := by
            funext y; exact h _ (by rw [occ_true]; omega)
          rw [this, cr_zero]; rfl
        | succ k => exact ih (k := k) (fun y hy => h _ (by rw [occ_true]; omega)) _ _ hx'
      simp [a, h0 _ hx']

lemma Slater.deg {ψ : Fock n} (h : Slater ψ) : ∃ k, Deg k ψ := by
  induction h with
  | vac =>
    refine ⟨0, fun x hx => if_neg fun q => hx ?_⟩
    simp [occ, q]
  | cr v _ ih => obtain ⟨k, h⟩ := ih; exact ⟨k+1, h.cr v⟩
  | smul c _ ih => obtain ⟨k, h⟩ := ih; exact ⟨k, h.smul c⟩

/-! ### Means under the two branches -/
def wt (ψ : Fock n) (g : (Fin n → Bool) → ℝ) : ℝ := ∑ x, ‖ψ x‖ ^ 2 * g x

/-- Changing one bit changes the value by at most L. -/
def Lip (L : ℝ) (g : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x i b, |g (Function.update x i b) - g x| ≤ L

lemma mono_of_step {g : (Fin n → Bool) → ℝ}
    (h : ∀ x i, x i = false → g x ≤ g (Function.update x i true)) : Monotone g := by
  suffices ∀ m : ℕ, ∀ x y : Fin n → Bool, x ≤ y → #{i | x i ≠ y i} = m → g x ≤ g y from
    fun x y e => this _ x y e rfl
  intro m
  induction m with
  | zero =>
    intro x y _ hm
    have : x = y := by
      funext i
      by_contra q
      have : i ∈ ({i | x i ≠ y i} : Finset (Fin n)) := mem_filter.mpr ⟨mem_univ i, q⟩
      rw [card_eq_zero.mp hm] at this
      exact absurd this (notMem_empty i)
    rw [this]
  | succ m ih =>
    intro x y e hm
    obtain ⟨i, hi⟩ := card_pos.mp (by rw [hm]; omega : 0 < #{i | x i ≠ y i})
    have hi := (mem_filter.mp hi).2
    have ei := e i
    have hx : x i = false := by
      revert ei hi; cases x i <;> cases y i <;> simp
    have hy : y i = true := by
      revert hi; rw [hx]; cases y i <;> simp
    refine (h x i hx).trans (ih _ y ?_ ?_)
    · intro j
      by_cases q : j = i
      · subst q; simp [hy]
      · simpa [q] using e j
    · have : ({j | Function.update x i true j ≠ y j} : Finset (Fin n)) =
          ({j | x j ≠ y j} : Finset (Fin n)).erase i := by
        ext j
        by_cases q : j = i
        · subst q; simp [hy]
        · simp [q]
      rw [this, card_erase_of_mem (mem_filter.mpr ⟨mem_univ i, hi⟩ : i ∈ ({j | x j ≠ y j} : Finset (Fin n))), hm]; rfl

lemma occ_update {x : Fin n → Bool} {i : Fin n} (h : x i = false) :
    occ (Function.update x i true) = occ x + 1 := by
  unfold occ
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => if x j then 1 else 0) (mem_univ i)]
  have : ∑ j ∈ univ.erase i, (if Function.update x i true j then 1 else 0) =
      ∑ j ∈ univ.erase i, if x j then 1 else 0 :=
    sum_congr rfl fun j hj => by simp [ne_of_mem_erase hj]
  rw [this]; simp [h, add_comm]

lemma wt_occ {k : ℕ} {ψ : Fock n} (h : Deg k ψ) : wt ψ (fun x => occ x) = k * nrm ψ := by
  unfold wt nrm
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases q : occ x = k
  · simp only [q]; exact mul_comm _ _
  · simp [h x q]

/-- Comparison of increasing functions, with weights not normalized. -/
theorem branch_mono {W : Fock n} {v : Fin n → ℂ} (h : an v W = 0) {φ : (Fin n → Bool) → ℝ}
    (hφ : Monotone φ) : len v * wt W φ ≤ wt (cr v W) φ := by
  have e : an v (cr v W) = (len v : ℂ) • W := by
    have := car v v W
    rwa [h, cr_zero, add_zero, dot_self] at this
  have total : nrm (cr v W) = len v * nrm W := by
    have := car_norm v W
    rw [h] at this
    have z : nrm (0 : Fock n) = 0 := by simp [nrm]
    linarith
  rcases (len_nonneg v).eq_or_lt with z | pos
  · have hv := len_eq_zero z.symm
    rw [hv, cr_v0]; simp [len, wt]
  let c := ∑ x, |φ x|
  have hc (x) : 0 ≤ φ x + c := by
    have := single_le_sum (f := fun x => |φ x|) (fun _ _ => abs_nonneg _) (mem_univ x)
    linarith [neg_abs_le (φ x)]
  have key := upper_mono (D := fun x => len v * ‖W x‖ ^ 2 - ‖cr v W x‖ ^ 2) (φ := fun x => φ x + c)
    ?_ (fun x y q => by linarith [hφ q]) hc
  · have s : ∑ x, (len v * ‖W x‖ ^ 2 - ‖cr v W x‖ ^ 2) * (φ x + c) =
        len v * wt W φ - wt (cr v W) φ + c * (len v * nrm W - nrm (cr v W)) := by
      simp only [wt, nrm, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [s, total, sub_self, mul_zero, add_zero] at key
    linarith
  · intro U hU
    have := an_upper hU v (cr v W)
    rw [e] at this
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, ← mul_sum] at this
    rw [sq, mul_assoc] at this
    have := le_of_mul_le_mul_left this pos
    rw [sum_sub_distrib, ← mul_sum]
    linarith

/-- Means of a Lipschitz function under the two branches differ by at most L. -/
theorem branch_lip {W : Fock n} (hW : Slater W) {v : Fin n → ℂ} (h : an v W = 0) {L : ℝ}
    {g : (Fin n → Bool) → ℝ} (hg : Lip L g) :
    |wt (cr v W) g - len v * wt W g| ≤ L * nrm (cr v W) := by
  obtain ⟨k, hk⟩ := hW.deg
  have total : nrm (cr v W) = len v * nrm W := by
    have := car_norm v W
    rw [h] at this
    have z : nrm (0 : Fock n) = 0 := by simp [nrm]
    linarith
  have o1 := wt_occ hk
  have o2 := wt_occ (hk.cr v)
  have lin (ψ : Fock n) (a : ℝ) : wt ψ (fun x => L * occ x + a * g x) =
      L * wt ψ (fun x => occ x) + a * wt ψ g := by
    simp only [wt, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have m (a : ℝ) (ha : |a| = 1) : Monotone fun x => L * (occ x : ℝ) + a * g x := by
    refine mono_of_step fun x i hx => ?_
    have := hg x i true
    have t : |a * (g (Function.update x i true) - g x)| ≤ L := by rwa [abs_mul, ha, one_mul]
    rw [occ_update hx]; push_cast
    linarith [neg_abs_le (a * (g (Function.update x i true) - g x))]
  have p := branch_mono h (m 1 (by simp))
  have q := branch_mono h (m (-1) (by simp))
  rw [lin, lin, o1, o2, total] at p q
  push_cast at p q
  rw [total]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Entropy
