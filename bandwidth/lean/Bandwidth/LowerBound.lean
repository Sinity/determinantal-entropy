-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Bandwidth.ProjectionBound

/-! # Stage 3: the lower bound in (1)

For b ≥ 3 it follows from (2). For b = 1, 2 a kernel with diagonal 1/2 and neighbours 1/4 is read
site by site along the event that all bits of the window are ones. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Bandwidth
open Finset Matrix MeasureTheory
open scoped ComplexOrder

/-! ## The information about a bit from below -/

lemma eta_perspective {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    eta x y = (x + y) * Real.binEntropy (x / (x + y)) := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have hx : x = 0 := by linarith
    have hy : y = 0 := by linarith
    simp [hx, hy, eta]
  · have a := eta_hom (x + y) (x / (x + y)) (1 - x / (x + y)) h.le
    rw [mul_div_cancel₀ _ h.ne', show (x + y) * (1 - x / (x + y)) = y by field_simp; ring] at a
    rw [a, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, eta, add_sub_cancel,
      Real.negMulLog_one, sub_zero]

/-- The binary entropy has curvature at least 4. -/
lemma curved : ConcaveOn ℝ (Set.Icc 0 1) fun p => Real.binEntropy p + 2 * p ^ 2 := by
  have hd (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt (fun p => Real.binEntropy p + 2 * p ^ 2)
      (Real.log (1 - p) - Real.log p + 4 * p) p := by
    have a := Real.hasDerivAt_binEntropy hp.1.ne' hp.2.ne
    have b := ((hasDerivAt_id p).pow 2).const_mul 2
    refine (a.add b).congr_deriv ?_
    simp only [id]; push_cast; ring
  have hd2 (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt
      (fun p => Real.log (1 - p) - Real.log p + 4 * p) (-(1 / (p * (1 - p))) + 4) p := by
    have p1 : 1 - p ≠ 0 := by linarith [hp.2]
    have a := ((hasDerivAt_id p).const_sub 1).log p1
    have b := Real.hasDerivAt_log hp.1.ne'
    have c := (hasDerivAt_id p).const_mul 4
    refine ((a.sub b).add c).congr_deriv ?_
    have := hp.1.ne'
    simp only [id]; field_simp; ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    (by fun_prop) (f' := fun p => Real.log (1 - p) - Real.log p + 4 * p)
    (f'' := fun p => -(1 / (p * (1 - p))) + 4) ?_ ?_ ?_
  · intro p hp; rw [interior_Icc] at hp ⊢; exact (hd p hp).hasDerivWithinAt
  · intro p hp; rw [interior_Icc] at hp ⊢; exact (hd2 p hp).hasDerivWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    have p0 : 0 < p * (1 - p) := mul_pos hp.1 (by linarith [hp.2])
    have : 4 ≤ 1 / (p * (1 - p)) := by
      rw [le_div_iff₀ p0]; nlinarith [sq_nonneg (2 * p - 1)]
    linarith

/-- The information is at least twice the variance of the prediction. -/
lemma information_ge {α : Type*} [Fintype α] {x y : α → ℝ} (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a)
    {p : ℝ} (hp : ∑ a, x a = p) (hp' : ∑ a, y a = 1 - p) :
    2 * (∑ a, second (x a) (y a) - p ^ 2) ≤ eta p (1 - p) - ∑ a, eta (x a) (y a) := by
  have w0 (a : α) : 0 ≤ x a + y a := add_nonneg (hx a) (hy a)
  have wt (a : α) : (x a + y a) * (x a / (x a + y a)) = x a := by
    rcases (w0 a).eq_or_lt with h | h
    · rw [← h, zero_mul]; linarith [hx a, hy a]
    · field_simp
  have j := curved.le_map_sum (t := univ) (w := fun a => x a + y a)
    (p := fun a => x a / (x a + y a)) (fun a _ => w0 a)
    (by rw [sum_add_distrib, hp, hp']; ring)
    fun a _ => ⟨div_nonneg (hx a) (w0 a), div_le_one_of_le₀ (by linarith [hy a]) (w0 a)⟩
  simp only [smul_eq_mul, wt, hp] at j
  have t (a : α) : (x a + y a) * (Real.binEntropy (x a / (x a + y a)) +
      2 * (x a / (x a + y a)) ^ 2) = eta (x a) (y a) + 2 * second (x a) (y a) := by
    rw [mul_add, ← eta_perspective (hx a) (hy a), second]
    congr 1
    rcases (w0 a).eq_or_lt with h | h
    · rw [← h]; simp
    · field_simp
  simp only [t, sum_add_distrib, ← mul_sum] at j
  have p0 : 0 ≤ p := by rw [← hp]; exact sum_nonneg fun a _ => hx a
  have p1 : 0 ≤ 1 - p := by rw [← hp']; exact sum_nonneg fun a _ => hy a
  have e : eta p (1 - p) = Real.binEntropy p := by
    rw [eta_perspective p0 p1, add_sub_cancel, one_mul, div_one]
  rw [e]
  linarith

/-! ## Reading along the ones -/

variable {n : ℕ}

/-- The tridiagonal kernel after some ones: the nearest site has probability q and edge z to the
    target. -/
structure Tri (K : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) (q z : ℝ) : Prop where
  contr : Contr K
  first : ∀ i : Fin n, (i : ℕ) = 0 → K (Sum.inl i) (Sum.inl i) = q
  diag : ∀ i : Fin n, (i : ℕ) ≠ 0 → K (Sum.inl i) (Sum.inl i) = 1 / 2
  next : ∀ i j : Fin n, (j : ℕ) = i + 1 → K (Sum.inl i) (Sum.inl j) = 1 / 4
  far : ∀ i j : Fin n, (i : ℕ) + 1 < j → K (Sum.inl i) (Sum.inl j) = 0
  edge : ∀ i : Fin n, (i : ℕ) = 0 → K (Sum.inl i) (Sum.inr ()) = z
  col : ∀ i : Fin n, (i : ℕ) ≠ 0 → K (Sum.inl i) (Sum.inr ()) = 0

lemma real_symm {V : Type*} [Fintype V] [DecidableEq V] {K : Matrix V V ℝ} (h : Contr K) (x y : V) :
    K x y = K y x := by simpa using (h.herm.apply x y).symm

/-- One site: the information is at least 8z⁴. -/
lemma tri_base {K : Matrix (Fin (1 + 0) ⊕ Unit) (Fin (1 + 0) ⊕ Unit) ℝ} {q z : ℝ} (h : Tri K q z)
    (h0 : 0 < q) (h1 : q < 1) : 8 * z ^ 4 ≤
      Obs eta K (near (Nat.zero_le _)) (Sum.inr ()) - Obs eta K (near le_rfl) (Sum.inr ()) := by
  set p := K (Sum.inr ()) (Sum.inr ()) with hp
  have cM := h.contr.sub (first 1 0).injective
  have hm (z' : Bool) : ∑ w : Fin (1 + 0) → Bool, mass K (Sum.elim w fun _ => z') =
      if z' then p else 1 - p := mass_target K z'
  have low := information_ge (x := fun w => mass K (Sum.elim w fun _ => true))
    (y := fun w => mass K (Sum.elim w fun _ => false)) (fun w => h.contr.mass_nonneg _)
    (fun w => h.contr.mass_nonneg _) (hm true) (hm false)
  rw [← obs_all second, ← obs_all eta] at low
  have s : Obs second K (near le_rfl) (Sum.inr ()) = p ^ 2 + z ^ 4 / (q * (1 - q)) := by
    rw [obs_read second_hom h.contr (w := 0) (n := 0) le_rfl, sum_site, mass_site, mass_site]
    have q' : (K.submatrix (first 1 0) (first 1 0)) (Sum.inl 0) (Sum.inl 0) = q := h.first 0 rfl
    have e (c : Bool) : schur (K.submatrix (first 1 0) (first 1 0)) (fun _ => c) (Sum.inr ())
        (Sum.inr ()) = p - z ^ 2 * (q - if c then 0 else 1)⁻¹ := by
      rw [schur_site cM.herm, q']
      have a1 : (K.submatrix (first 1 0) (first 1 0)) (Sum.inl 0) (Sum.inr (Sum.inr ())) = z :=
        h.edge 0 rfl
      have a2 : (K.submatrix (first 1 0) (first 1 0)) (Sum.inr (Sum.inr ())) (Sum.inl 0) = z := by
        rw [real_symm cM, a1]
      rw [a1, a2, ← sq]
      rfl
    have o (c : Bool) : Obs second (schur (K.submatrix (first 1 0) (first 1 0)) fun _ => c)
        (near (le_refl 0)) (Sum.inr ()) = (p - z ^ 2 * (q - if c then 0 else 1)⁻¹) ^ 2 := by
      rw [obs_empty, second, add_sub_cancel, div_one, RCLike.re_to_real, e]
    rw [o, o, RCLike.re_to_real, q']
    simp only [ite_true, Bool.false_eq_true, ite_false, sub_zero]
    have q1 : (q - 1)⁻¹ = -(1 - q)⁻¹ := by rw [neg_inv, neg_sub]
    have : 1 - q ≠ 0 := by linarith
    rw [q1]
    field_simp
    ring
  have b : 4 * z ^ 4 ≤ z ^ 4 / (q * (1 - q)) := by
    rw [le_div_iff₀ (mul_pos h0 (by linarith))]
    have : 0 ≤ z ^ 4 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (2 * q - 1))]
  rw [obs_empty]
  change _ ≤ eta p (1 - p) - _
  rw [s] at low
  simp only [ite_true] at low
  linarith

/-- Reading a one: the next edge is at least half as large. -/
lemma tri_step {K : Matrix (Fin (1 + n) ⊕ Unit) (Fin (1 + n) ⊕ Unit) ℝ} {q z : ℝ} (h : Tri K q z)
    (h0 : 1 / 4 ≤ q) :
    Tri (schur (K.submatrix (first 1 n) (first 1 n)) fun _ => true) (1 / 2 - 1 / (16 * q))
      (-(z / (4 * q))) := by
  set M := K.submatrix (first 1 n) (first 1 n)
  have q0 : 0 < q := by linarith
  have cM : Contr M := h.contr.sub (first 1 n).injective
  have q' : M (Sum.inl 0) (Sum.inl 0) = q := h.first (Fin.castAdd n 0) rfl
  have ne : mass M.toBlocks₁₁ (fun _ => true) ≠ 0 := by
    rw [mass_site, ite_eq_left rfl, RCLike.re_to_real, q']; exact q0.ne'
  have e (x y : Fin n ⊕ Unit) : schur M (fun _ => true) x y = M (Sum.inr x) (Sum.inr y) -
      M (Sum.inl 0) (Sum.inr x) * M (Sum.inl 0) (Sum.inr y) * q⁻¹ := by
    rw [schur_site cM.herm, RCLike.re_to_real, q', real_symm cM (Sum.inr x) (Sum.inl 0)]
    simp
  have a1 (i : Fin n) (hi : (i : ℕ) = 0) : M (Sum.inl 0) (Sum.inr (Sum.inl i)) = 1 / 4 :=
    h.next (Fin.castAdd n 0) (Fin.natAdd 1 i) (by simp [hi])
  have a2 (i : Fin n) (hi : (i : ℕ) ≠ 0) : M (Sum.inl 0) (Sum.inr (Sum.inl i)) = 0 :=
    h.far (Fin.castAdd n 0) (Fin.natAdd 1 i) (by simp; omega)
  have a3 : M (Sum.inl 0) (Sum.inr (Sum.inr ())) = z := h.edge (Fin.castAdd n 0) rfl
  refine ⟨cM.schur (pdet_ne cM.layer.herm ne), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [e, a1 i hi]
    rw [show M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) = 1 / 2 from
      h.diag (Fin.natAdd 1 i) (by simp)]
    field_simp; ring
  · intro i hi
    rw [e, a2 i hi, zero_mul, zero_mul, sub_zero]
    exact h.diag (Fin.natAdd 1 i) (by simp)
  · intro i j hij
    rw [e, a2 j (by omega), mul_zero, zero_mul, sub_zero]
    exact h.next (Fin.natAdd 1 i) (Fin.natAdd 1 j) (by simp; omega)
  · intro i j hij
    rw [e, a2 j (by omega), mul_zero, zero_mul, sub_zero]
    exact h.far (Fin.natAdd 1 i) (Fin.natAdd 1 j) (by simp; omega)
  · intro i hi
    rw [e, a1 i hi, a3]
    rw [show M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())) = 0 from
      h.col (Fin.natAdd 1 i) (by simp)]
    field_simp; ring
  · intro i hi
    rw [e, a2 i hi, zero_mul, zero_mul, sub_zero]
    exact h.col (Fin.natAdd 1 i) (by simp)

theorem tri_bound (w : ℕ) : ∀ (m n : ℕ) (_ : m = w) (_ : n = w + 1) (h : m ≤ n)
    (K : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) (q z : ℝ), Tri K q z → 1 / 4 ≤ q → q ≤ 1 / 2 →
    8 * z ^ 4 * (1 / 64) ^ w ≤
      Obs eta K (near h) (Sum.inr ()) - Obs eta K (near le_rfl) (Sum.inr ()) := by
  induction w with
  | zero =>
    rintro m n rfl hn h K q z hK h0 h1
    obtain rfl : n = 1 + 0 := hn
    rw [pow_zero, mul_one]
    exact tri_base hK (by linarith) (by linarith)
  | succ w ih =>
    rintro m n hm hn h K q z hK h0 h1
    obtain ⟨m', rfl⟩ : ∃ m', m = 1 + m' := ⟨w, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = 1 + n' := ⟨w + 1, by omega⟩
    have hm' : m' ≤ n' := by omega
    have q0 : 0 < q := by linarith
    have hT := tri_step hK h0
    have cM := hK.contr.sub (first 1 n').injective
    rw [obs_read eta_hom hK.contr hm', obs_read eta_hom hK.contr le_rfl, ← sum_sub_distrib,
      sum_site, mass_site, mass_site]
    have q' : (K.submatrix (first 1 n') (first 1 n')) (Sum.inl 0) (Sum.inl 0) = q :=
      hK.first (Fin.castAdd n' 0) rfl
    simp only [ite_true, Bool.false_eq_true, ite_false, RCLike.re_to_real, q', ← mul_sub]
    have b := ih m' n' (by omega) (by omega) hm' _ _ _ hT
      (by
        rw [le_sub_comm, div_le_iff₀ (by positivity)]; linarith)
      (by
        have : 0 < 1 / (16 * q) := by positivity
        linarith)
    have ne : mass (K.submatrix (first 1 n') (first 1 n')).toBlocks₁₁ (fun _ => false) ≠ 0 := by
      rw [mass_site, RCLike.re_to_real, q']
      simp only [Bool.false_eq_true, ite_false]
      linarith
    have c : 0 ≤ (1 - q) * (Obs eta (schur (K.submatrix (first 1 n') (first 1 n')) fun _ => false)
        (near hm') (Sum.inr ()) - Obs eta (schur (K.submatrix (first 1 n') (first 1 n'))
          fun _ => false) (near le_rfl) (Sum.inr ())) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr (near_mono eta_persp hm' le_rfl
        (cM.schur (pdet_ne cM.layer.herm ne))))
    have d := mul_le_mul_of_nonneg_left b q0.le
    refine le_trans ?_ (add_le_add d c)
    rw [add_zero, pow_succ]
    have z4 : z ^ 4 / 16 ≤ (-(z / (4 * q))) ^ 4 := by
      rw [Even.neg_pow (by decide), div_pow]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have : 4 * q ≤ 2 := by linarith
      calc (4 * q) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = 16 := by norm_num
    have p0 : (0:ℝ) ≤ (1 / 64) ^ w := by positivity
    calc 8 * z ^ 4 * ((1 / 64) ^ w * (1 / 64)) = 1 / 4 * (8 * (z ^ 4 / 16) * (1 / 64) ^ w) := by ring
      _ ≤ q * (8 * (-(z / (4 * q))) ^ 4 * (1 / 64) ^ w) := by
        refine mul_le_mul h0 ?_ (by positivity) q0.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z4 (by norm_num)) p0

/-! ## The tridiagonal kernel -/

/-- Distance from the target, as an index among n + 2 numbers. -/
def pos (n : ℕ) : Fin n ⊕ Unit → Fin (n + 2) :=
  Sum.elim (fun i => ⟨i + 1, by omega⟩) fun _ => ⟨0, by omega⟩

/-- The next index. -/
def pos' (n : ℕ) : Fin n ⊕ Unit → Fin (n + 2) :=
  Sum.elim (fun i => ⟨i + 2, by omega⟩) fun _ => ⟨1, by omega⟩

def shift (n : ℕ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).submatrix (pos n) (pos' n)

/-- Diagonal 1/2, neighbours 1/4. -/
def tri (n : ℕ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  (1 / 4 : ℝ) • (1 + shift n + (shift n)ᵀ + 1)

lemma pos_inj (n : ℕ) : Function.Injective (pos n) := by
  rintro (a | a) (b | b) h <;> simp_all [pos, Fin.ext_iff]

lemma pos'_inj (n : ℕ) : Function.Injective (pos' n) := by
  rintro (a | a) (b | b) h <;> simp_all [pos', Fin.ext_iff]

lemma tri_contr (n : ℕ) : Contr (tri n) := by
  let A : Matrix (Fin n ⊕ Unit) (Fin (n + 2)) ℝ :=
    (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).submatrix (pos n) id
  let B : Matrix (Fin n ⊕ Unit) (Fin (n + 2)) ℝ :=
    (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).submatrix (pos' n) id
  have g (e f : Fin n ⊕ Unit → Fin (n + 2)) :
      (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).submatrix e id *
        ((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).submatrix f id)ᵀ =
      (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).submatrix e f := by
    ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  have aa : A * Aᵀ = 1 := by rw [g, submatrix_one _ (pos_inj n)]
  have bb : B * Bᵀ = 1 := by rw [g, submatrix_one _ (pos'_inj n)]
  have ab : A * Bᵀ = shift n := g _ _
  have ba : B * Aᵀ = (shift n)ᵀ := by rw [← ab, transpose_mul, transpose_transpose]
  have four : (0:ℝ) ≤ 1 / 4 := by norm_num
  constructor
  · have := (posSemidef_self_mul_conjTranspose (A + B)).smul four
    rw [conjTranspose_eq_transpose_of_trivial, transpose_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, aa, ab, ba, bb] at this
    convert this using 1
    rw [tri, ← add_assoc]
  · have := (posSemidef_self_mul_conjTranspose (A - B)).smul four
    rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, aa, ab, ba, bb] at this
    convert this using 1
    rw [tri]; module

lemma tri_apply (n : ℕ) (x y : Fin n ⊕ Unit) : tri n x y =
    1 / 4 * ((if x = y then 1 else 0) + (if pos n x = pos' n y then 1 else 0) +
      (if pos n y = pos' n x then 1 else 0) + if x = y then 1 else 0) := by
  simp only [tri, shift, Matrix.smul_apply, Matrix.add_apply, transpose_apply, submatrix_apply,
    Matrix.one_apply, smul_eq_mul]

lemma tri_tri (n : ℕ) : Tri (tri n) (1 / 2) (1 / 4) := by
  refine ⟨tri_contr n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; rw [tri_apply]; simp [pos, pos']; norm_num
  · intro i _; rw [tri_apply]; simp [pos, pos']; norm_num
  · intro i j hij
    have h1 : i ≠ j := fun q => by rw [q] at hij; omega
    rw [tri_apply]; simp [pos, pos', h1, hij]
  · intro i j hij
    have h1 : i ≠ j := fun q => by rw [q] at hij; omega
    have h2 : (i : ℕ) ≠ j + 1 := by omega
    have h3 : (j : ℕ) ≠ i + 1 := by omega
    rw [tri_apply]; simp [pos, pos', h1, h2, h3]
  · intro i hi; rw [tri_apply]; simp [pos, pos', hi]
  · intro i hi; rw [tri_apply]; simp [pos, pos', hi]

lemma tri_banded {b : ℕ} (hb : 1 ≤ b) (n : ℕ) : Banded b (tri n) := by
  have h := tri_tri n
  have s := real_symm (tri_contr n)
  have c (i : Fin n) (hi : b ≤ i) : tri n (Sum.inl i) (Sum.inr ()) = 0 := h.col i (by omega)
  refine ⟨fun i j hij => ?_, c, fun i hi => by rw [s, c i hi]⟩
  rcases hij with q | q
  · exact h.far i j (by omega)
  · rw [s]; exact h.far j i (by omega)

/-! ## The rate -/

lemma le_L {b w : ℕ} {r : ℝ} (hr : r ∈ losses b w) : r ≤ L b w := le_csSup (losses_bdd b w) hr

/-- The tridiagonal kernel, for all b ≥ 1. -/
theorem lower_small {b : ℕ} (hb : 1 ≤ b) (w : ℕ) : 1 / 32 * (1 / 64 : ℝ) ^ w ≤ L b w := by
  have h := tri_bound w w (w + 1) rfl rfl (Nat.le_succ w) _ _ _ (tri_tri (w + 1)) (by norm_num) le_rfl
  obtain ⟨E, μ, i, hk, hμ, l⟩ := on_line (tri_contr (w + 1)) (tri_banded hb (w + 1)) (Nat.le_succ w)
  rw [l] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_L ⟨_, _, μ, i, hk, hμ, rfl⟩))
  norm_num

lemma projection_losses {b w : ℕ} {r : ℝ} (hr : r ∈ projectionLosses b w) : r ∈ losses b w := by
  obtain ⟨n, Q, μ, i, -, -, hk, hμ, rfl⟩ := hr
  exact ⟨n, _, μ, i, hk, hμ, rfl⟩

/-- Stage 3. -/
theorem lowerBound : Lower := by
  intro b w hb
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have w0 : (0:ℝ) ≤ w := Nat.cast_nonneg w
  have l1 := Real.log_two_lt_d9
  have l2 := Real.log_two_gt_d9
  norm_num at l1 l2
  rcases Nat.lt_or_ge b 3 with h3 | h3
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (lower_small hb w)
    have b2 : (b:ℝ) ≤ 2 := by exact_mod_cast (by omega : b ≤ 2)
    have e : (1 / 64 : ℝ) = Real.exp (-(6 * Real.log 2)) := by
      rw [Real.exp_neg, show 6 * Real.log 2 = Real.log 2 * ((6:ℕ):ℝ) by push_cast; ring,
        Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      norm_num
    rw [e, ← Real.exp_natCast_mul, Real.exp_le_exp, div_le_iff₀ (by positivity)]
    have : (b:ℝ) ^ 2 ≤ 4 := by nlinarith
    have : 6 * Real.log 2 * (b:ℝ) ^ 2 ≤ 54 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this w0]
  · obtain ⟨r, hr, hb'⟩ := lowerProjection b w _ h3 rfl
    refine le_trans ?_ (hb'.trans (le_L (projection_losses hr)))
    set k := (b + 1) / 4 with hk
    have k1 : 1 ≤ k := by omega
    have bk : b ≤ 6 * k := by omega
    have k0 : (1:ℝ) ≤ k := by exact_mod_cast k1
    have bk' : (b:ℝ) ≤ 6 * k := by exact_mod_cast bk
    set T := ⌈(w : ℝ) / (2 * k)⌉₊
    have hT : (T:ℝ) ≤ w / (2 * k) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    set s := Real.log ((k + 3) / k) with hs
    have q0 : (0:ℝ) < (k + 3) / k := by positivity
    have s0 : 0 ≤ s := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    have s1 : s ≤ 3 / k := by
      have := Real.log_le_sub_one_of_pos q0
      have e : ((k:ℝ) + 3) / k - 1 = 3 / k := by field_simp; ring
      rwa [e] at this
    have s2 : 1 / 4 ≤ Real.exp (-s) := by
      rw [Real.exp_neg, hs, Real.exp_log q0, inv_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have base : (k:ℝ) / (k + 3) = Real.exp (-s) := by
      rw [Real.exp_neg, hs, Real.exp_log q0, inv_div]
    have p : 1 / 4 * Real.exp (-54 * (w:ℝ) / (b:ℝ) ^ 2) ≤ ((k:ℝ) / (k + 3)) ^ T := by
      rw [base, ← Real.exp_natCast_mul]
      calc _ ≤ Real.exp (-s) * Real.exp (-(3 * w / (2 * (k:ℝ) ^ 2))) := by
            refine mul_le_mul s2 ?_ (Real.exp_pos _).le (Real.exp_pos _).le
            rw [Real.exp_le_exp, neg_mul, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity)
              (by positivity)]
            have : (b:ℝ) ^ 2 ≤ 36 * (k:ℝ) ^ 2 := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_left this w0]
        _ = Real.exp (-s + -(3 * w / (2 * (k:ℝ) ^ 2))) := (Real.exp_add _ _).symm
        _ ≤ _ := by
          rw [Real.exp_le_exp]
          have a := mul_le_mul_of_nonneg_right hT s0
          have c : (w:ℝ) / (2 * k) * s ≤ w / (2 * k) * (3 / k) :=
            mul_le_mul_of_nonneg_left s1 (by positivity)
          have e : (w:ℝ) / (2 * k) * (3 / k) = 3 * w / (2 * (k:ℝ) ^ 2) := by field_simp
          rw [e] at c
          linarith
    have x0 := Real.exp_pos (-54 * (w:ℝ) / (b:ℝ) ^ 2)
    have := mul_le_mul_of_nonneg_left p (by linarith : (0:ℝ) ≤ Real.log 2)
    nlinarith

/-- **The theorem on one site**, label `worst` in bandwidth.tex. -/
theorem worst : OneSite := ⟨upper, lowerProjection, lowerBound⟩

end Bandwidth
