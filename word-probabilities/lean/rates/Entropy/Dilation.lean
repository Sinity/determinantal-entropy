import Entropy.Concentration
import Entropy.Process
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Every determinantal word law is a marginal of a created state on twice as many sites. -/
noncomputable section
namespace Entropy
open Finset Flip
open Matrix hiding row
open scoped ComplexConjugate ComplexOrder MatrixOrder

/-- Successive creation from the vacuum. -/
def slat {n : ℕ} : ∀ {k : ℕ}, (Fin k → Fin n → ℂ) → Fock n
  | 0, _ => vac n
  | _+1, v => cr (v 0) (slat (Fin.tail v))

variable {n : ℕ}

lemma slat_slater {k : ℕ} (v : Fin k → Fin n → ℂ) : Slater (slat v) := by
  induction k with
  | zero => exact .vac
  | succ k ih => exact (ih _).cr _

lemma cr_sum {ι : Type*} (s : Finset ι) (v : Fin n → ℂ) (f : ι → Fock n) :
    cr v (∑ i ∈ s, f i) = ∑ i ∈ s, cr v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cr_zero]
  | insert a s h ih => rw [sum_insert h, sum_insert h, cr_add, ih]

lemma ip_sum {ι : Type*} (s : Finset ι) (φ : Fock n) (f : ι → Fock n) :
    ip φ (∑ i ∈ s, f i) = ∑ i ∈ s, ip φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip]
  | insert a s h ih => rw [sum_insert h, sum_insert h, ip_add, ih]

/-- Annihilation expands over the created vectors. -/
lemma an_slat {k : ℕ} (a : Fin n → ℂ) (b : Fin (k+1) → Fin n → ℂ) :
    an a (slat b) = ∑ j : Fin (k+1), ((-1 : ℂ) ^ (j : ℕ) * dot a (b j)) • slat (fun i => b (j.succAbove i)) := by
  induction k with
  | zero =>
    have := car a (b 0) (vac n)
    rw [an_vac, cr_zero, add_zero] at this
    rw [Fin.sum_univ_one]
    simpa [slat] using this
  | succ k ih =>
    have c := eq_sub_of_add_eq (car a (b 0) (slat (Fin.tail b)))
    change an a (cr (b 0) (slat (Fin.tail b))) = _
    rw [c, ih, cr_sum, sub_eq_add_neg, ← sum_neg_distrib]
    refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_mul, Fin.zero_succAbove]; rfl
    · refine sum_congr rfl fun j _ => ?_
      have e : slat (fun i => b (j.succ.succAbove i)) =
          cr (b 0) (slat fun i => Fin.tail b (j.succAbove i)) := by
        change cr (b (j.succ.succAbove 0)) (slat fun i => b (j.succ.succAbove i.succ)) = _
        simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]; rfl
      rw [e, cr_smul, Fin.val_succ, pow_succ]
      change _ = ((-1) ^ (j:ℕ) * -1 * dot a (Fin.tail b j)) • _
      module

lemma ip_vac : ip (vac n) (vac n) = 1 := by
  induction n with
  | zero => simp [ip, vac]
  | succ n ih => rw [ip_succ, vac_false, vac_true, ih]; simp [ip]

theorem gram {k : ℕ} (a b : Fin k → Fin n → ℂ) :
    ip (slat a) (slat b) = (of fun i j => dot (a i) (b j)).det := by
  induction k with
  | zero => simp [slat, ip_vac]
  | succ k ih =>
    have e : ip (slat a) (slat b) = ip (slat (Fin.tail a)) (an (a 0) (slat b)) := by
      rw [← ip_conj, ← ip_conj (an _ _), ← adjoint]; rfl
    rw [e, an_slat, ip_sum, det_succ_row_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [ip_smul, ih]; rfl

/-! ### Diagonal weights -/
def wgt (z : Fin n → ℂ) (x : Fin n → Bool) : ℂ := ∏ i, if x i then z i else 1
def dia (z : Fin n → ℂ) (ψ : Fock n) : Fock n := fun x => wgt z x * ψ x

lemma wgt_false (z : Fin (n+1) → ℂ) (y : Fin n → Bool) :
    wgt z (Fin.cons false y) = wgt (Fin.tail z) y := by
  unfold wgt; rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte, one_mul]; rfl
lemma wgt_true (z : Fin (n+1) → ℂ) (y : Fin n → Bool) :
    wgt z (Fin.cons true y) = z 0 * wgt (Fin.tail z) y := by
  unfold wgt; rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceIte]; rfl

lemma dia_false (z : Fin (n+1) → ℂ) (ψ : Fock (n+1)) :
    part false (dia z ψ) = dia (Fin.tail z) (part false ψ) := by
  funext y; simp only [part, dia, wgt_false]
lemma dia_true (z : Fin (n+1) → ℂ) (ψ : Fock (n+1)) :
    part true (dia z ψ) = z 0 • dia (Fin.tail z) (part true ψ) := by
  funext y; simp only [part, dia, wgt_true, Pi.smul_apply, smul_eq_mul, mul_assoc]
lemma dia_smul (z : Fin n → ℂ) (c : ℂ) (ψ : Fock n) : dia z (c • ψ) = c • dia z ψ := by
  funext y; simp only [dia, Pi.smul_apply, smul_eq_mul]; ring
lemma dia_sub (z : Fin n → ℂ) (φ ψ : Fock n) : dia z (φ - ψ) = dia z φ - dia z ψ := by
  funext y; simp only [dia, Pi.sub_apply]; ring

lemma dia_cr (z v : Fin n → ℂ) (ψ : Fock n) : dia z (cr v ψ) = cr (z * v) (dia z ψ) := by
  induction n with
  | zero => funext x; simp [dia, cr]
  | succ n ih =>
    have t : Fin.tail (z * v) = Fin.tail z * Fin.tail v := rfl
    apply fock_ext
    · rw [dia_false, cr_false, cr_false, dia_false, ih, t]
    · rw [dia_true, cr_true, cr_true, dia_false, dia_true, dia_sub, dia_smul, ih, t, cr_smul,
        Pi.mul_apply]
      module

lemma dia_vac (z : Fin n → ℂ) : dia z (vac n) = vac n := by
  funext x
  by_cases h : ∀ i, x i = false
  · simp [dia, vac, wgt, h]
  · simp [dia, vac, h]

lemma dia_slat {k : ℕ} (z : Fin n → ℂ) (v : Fin k → Fin n → ℂ) :
    dia z (slat v) = slat fun i => z * v i := by
  induction k with
  | zero => exact dia_vac z
  | succ k ih =>
    change dia z (cr (v 0) (slat (Fin.tail v))) = _
    rw [dia_cr, ih]; rfl

/-- Weighted sums determine a function on words. -/
lemma wgt_ext {f g : (Fin n → Bool) → ℂ} (h : ∀ z, ∑ x, f x * wgt z x = ∑ x, g x * wgt z x) :
    f = g := by
  induction n with
  | zero =>
    have := h 0
    simp only [wgt, univ_eq_empty, prod_empty, mul_one] at this
    funext x
    rwa [Fintype.sum_eq_single x fun y q => absurd (Subsingleton.elim y x) q,
      Fintype.sum_eq_single x fun y q => absurd (Subsingleton.elim y x) q] at this
  | succ n ih =>
    have s (f : (Fin (n+1) → Bool) → ℂ) (c : ℂ) (z : Fin n → ℂ) :
        ∑ x, f x * wgt (Fin.cons c z : Fin (n+1) → ℂ) x = ∑ y, f (Fin.cons false y) * wgt z y +
          c * ∑ y, f (Fin.cons true y) * wgt z y := by
      rw [sum_bits, mul_sum]
      congr 1
      · exact sum_congr rfl fun y _ => by rw [wgt_false, Fin.tail_cons]
      · exact sum_congr rfl fun y _ => by rw [wgt_true, Fin.tail_cons, Fin.cons_zero]; ring
    have h0 (z : Fin n → ℂ) := h (Fin.cons 0 z)
    have h1 (z : Fin n → ℂ) := h (Fin.cons 1 z)
    simp only [s, zero_mul, one_mul, add_zero] at h0 h1
    have a := ih h0
    have b := ih (f := fun y => f (Fin.cons true y)) (g := fun y => g (Fin.cons true y))
      fun z => by have := h1 z; rw [h0 z] at this; exact add_left_cancel this
    funext x
    rw [← Fin.cons_self_tail x]
    cases x 0
    · exact congrFun a _
    · exact congrFun b _

/-- Generating function of the word masses. -/
lemma gen (K : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    ∑ x, (pattern K x).det * wgt z x = (1 + (diagonal z - 1) * K).det := by
  let D := (Matrix.detRowAlternating (n := Fin n) (R := ℂ)).toMultilinearMap
  have h : (fun i => ∑ b, (if b then z i else 1) • row K i b) =
      fun i => (1 + (diagonal z - 1) * K : Matrix (Fin n) (Fin n) ℂ) i := by
    funext i j
    simp [row, sub_mul, diagonal_mul]; ring
  have e := D.map_sum (fun i (b : Bool) => (if b then z i else 1) • row K i b)
  rw [h] at e
  refine (e.trans (sum_congr rfl fun x _ => ?_)).symm
  rw [D.map_smul_univ (fun i => if x i then z i else 1) fun i => row K i (x i), smul_eq_mul,
    mul_comm]
  rfl

/-- **Dilation.** -/
theorem Contr.state {N : ℕ} {K : Matrix (Fin N) (Fin N) ℂ} (h : Contr K) :
    ∃ ψ : Fock (N+N), Slater ψ ∧ nrm ψ = 1 ∧ ∀ g : (Fin N → Bool) → ℝ,
      wt ψ (fun x => g fun i => x (Fin.castAdd N i)) = ∑ y, mass K y * g y := by
  obtain ⟨S, hS, hK⟩ : ∃ S : Matrix (Fin N) (Fin N) ℂ, Sᴴ = S ∧ S * S = K := by
    have k0 : 0 ≤ K := Matrix.nonneg_iff_posSemidef.mpr h.pos
    exact ⟨CFC.sqrt K, (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self K k0⟩
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr h.co)
  have hC : Cᴴ * C = 1 - K := hC.symm
  let v (j : Fin N) : Fin (N+N) → ℂ := Fin.append (fun i => S i j) fun i => C i j
  let ψ := slat v
  let res (x : Fin (N+N) → Bool) : Fin N → Bool := fun i => x (Fin.castAdd N i)
  let P (y : Fin N → Bool) : ℝ := ∑ x with res x = y, ‖ψ x‖ ^ 2
  have hP : (fun y => (P y : ℂ)) = fun y => (pattern K y).det := by
    refine wgt_ext fun z => ?_
    rw [gen]
    let Z : Fin (N+N) → ℂ := Fin.append z 1
    have hZ (x) : wgt Z x = wgt z (res x) := by
      unfold wgt
      rw [Fin.prod_univ_add, prod_eq_one (s := univ) (f := fun i : Fin N =>
        if x (Fin.natAdd N i) then Z (Fin.natAdd N i) else 1) (fun i _ => by
          simp only [Z, Fin.append_right, Pi.one_apply, ite_self]), mul_one]
      simp only [Z, Fin.append_left, res]
    have a : ∑ y, (P y : ℂ) * wgt z y = ip ψ (dia Z ψ) := by
      rw [ip, ← sum_fiberwise univ res]
      refine sum_congr rfl fun y _ => ?_
      simp only [P, Complex.ofReal_sum, Complex.ofReal_pow, sum_mul]
      refine sum_congr rfl fun x hx => ?_
      rw [dia, hZ, (mem_filter.mp hx).2, ← Complex.conj_mul']; ring
    rw [a, dia_slat, gram]
    have b : (of fun i j => dot (v i) (Z * v j)) = 1 + S * ((diagonal z - 1) * S) := by
      have b1 : (of fun i j => dot (v i) (Z * v j)) = Sᴴ * (diagonal z * S) + Cᴴ * C := by
        ext i j
        simp only [of_apply, dot, Fin.sum_univ_add, Matrix.add_apply, Matrix.mul_apply,
          conjTranspose_apply, diagonal_mul, Pi.mul_apply, v, Z, Fin.append_left,
          Fin.append_right, Pi.one_apply, one_mul]
        simp [diagonal_apply]
      rw [b1, hC, hS, ← hK]; noncomm_ring
    rw [b, det_one_add_mul_comm, Matrix.mul_assoc, hK]
  have hP' (y) : P y = mass K y := by
    exact congrArg Complex.re (congrFun hP y)
  have key (g : (Fin N → Bool) → ℝ) : wt ψ (fun x => g (res x)) = ∑ y, mass K y * g y := by
    rw [wt, ← sum_fiberwise univ res]
    refine sum_congr rfl fun y _ => ?_
    rw [← hP' y, sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  refine ⟨ψ, slat_slater v, ?_, key⟩
  have := key fun _ => 1
  rw [wt_const] at this
  simpa [h.law.mass] using this

/-- Exponential moments of a Lipschitz function of a determinantal word. -/
theorem Contr.moment {N : ℕ} {K : Matrix (Fin N) (Fin N) ℂ} (h : Contr K) {L : ℝ} (hL : 0 ≤ L)
    {g : (Fin N → Bool) → ℝ} (hg : Lip L g) (t : ℝ) :
    ∑ y, mass K y * Real.exp (t * g y) ≤
      Real.exp (t * ∑ y, mass K y * g y + N * (t ^ 2 * L ^ 2 / 2)) := by
  obtain ⟨ψ, hψ, h1, e⟩ := h.state
  have m := hψ.moment (m := N) hL (g := fun x => g fun i => x (Fin.castAdd N i)) ?_ ?_ t
  · rwa [h1, div_one, one_mul, e, e fun y => Real.exp (t * g y)] at m
  · intro x i b
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have : (fun i => Function.update x (Fin.castAdd N j) b (Fin.castAdd N i)) =
          Function.update (fun i => x (Fin.castAdd N i)) j b := by
        funext l
        by_cases q : l = j
        · subst q; simp
        · rw [Function.update_of_ne q, Function.update_of_ne fun e => q (Fin.castAdd_injective _ _ e)]
      simp only [this]; exact hg _ j b
    · have : (fun i => Function.update x (Fin.natAdd N j) b (Fin.castAdd N i)) =
          fun i => x (Fin.castAdd N i) := by
        funext l
        refine Function.update_of_ne (fun e => ?_) _ _
        have := congrArg Fin.val e
        simp at this; omega
      simp only [this, sub_self, abs_zero]; exact hL
  · intro x y q
    have : (fun i => x (Fin.castAdd N i)) = fun i => y (Fin.castAdd N i) :=
      funext fun i => q _ (by simp)
    simp only [this]

end Entropy
#print axioms Entropy.Contr.moment
