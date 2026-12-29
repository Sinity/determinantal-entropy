-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Bandwidth.Chain
import Mathlib.Analysis.Matrix.Order

/-! # Stage 2: the lower bound (2) by real orthogonal projections -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Bandwidth
open Finset Matrix MeasureTheory
open scoped ComplexOrder

/-! ## Binary entropy against variance -/

/-- The tangent at 1/2 of the convex function -log x/(1-x). -/
lemma log_tangent {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    (1 - x) * (2 - 4 * (1 - Real.log 2) * x) ≤ -Real.log x := by
  set c := 1 - Real.log 2 with hc
  have l1 := Real.log_two_lt_d9
  have l2 := Real.log_two_gt_d9
  have c1 : 1 / 4 < c := by rw [hc]; norm_num at l1 ⊢; linarith
  have c2 : c < 1 / 2 := by rw [hc]; norm_num at l2 ⊢; linarith
  let m : ℝ → ℝ := fun x => -Real.log x - (1 - x) * (2 - 4 * c * x)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt m (-((1 - 2 * x) * (1 - 4 * c * x)) / x) x := by
    have a := (Real.hasDerivAt_log hx.ne').neg
    have b := ((hasDerivAt_id x).const_sub 1).mul (((hasDerivAt_id x).const_mul (4 * c)).const_sub 2)
    refine HasDerivAt.congr_deriv (f := m) (a.sub b) ?_
    simp only [id]
    field_simp
    ring
  have mc (s : Set ℝ) (hs : ∀ x ∈ s, 0 < x) : ContinuousOn m s := fun x hx =>
    (hd x (hs x hx)).continuousAt.continuousWithinAt
  have m1 : m 1 = 0 := by simp [m]
  have mh : m (1 / 2) = 0 := by
    have : Real.log (1 / 2) = -Real.log 2 := by rw [← Real.log_inv]; norm_num
    simp only [m, this, hc]; ring
  suffices 0 ≤ m x by simp only [m] at this; linarith
  set r := 1 / (4 * c) with hr
  have r1 : 1 / 2 < r := by rw [hr]; exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have r2 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  have rc : 4 * c * r = 1 := by rw [hr]; field_simp
  rcases le_total x (1 / 2) with h | h
  · have anti : AntitoneOn m (Set.Icc x (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (mc _ fun y hy => h0.trans_le hy.1)
        (fun y hy => ?_) fun y hy => ?_
      all_goals rw [interior_Icc] at hy
      · exact (hd y (h0.trans hy.1)).differentiableAt.differentiableWithinAt
      · have y0 := h0.trans hy.1
        rw [(hd y y0).deriv]
        refine div_nonpos_of_nonpos_of_nonneg ?_ y0.le
        have : 0 ≤ (1 - 2 * y) * (1 - 4 * c * y) :=
          mul_nonneg (by linarith [hy.2]) (by nlinarith [hy.2])
        linarith
    have := anti ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    rwa [mh] at this
  rcases le_total x r with h' | h'
  · have mono : MonotoneOn m (Set.Icc (1 / 2) x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (mc _ fun y hy => by linarith [hy.1])
        (fun y hy => ?_) fun y hy => ?_
      all_goals
        rw [interior_Icc] at hy
        have y0 : 0 < y := by linarith [hy.1]
      · exact (hd y y0).differentiableAt.differentiableWithinAt
      · rw [(hd y y0).deriv]
        refine div_nonneg ?_ y0.le
        have : 0 ≤ (2 * y - 1) * (1 - 4 * c * y) :=
          mul_nonneg (by linarith [hy.1]) (by nlinarith [hy.2])
        linarith
    have := mono ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    rwa [mh] at this
  · have anti : AntitoneOn m (Set.Icc x 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (mc _ fun y hy => h0.trans_le hy.1)
        (fun y hy => ?_) fun y hy => ?_
      all_goals rw [interior_Icc] at hy
      · exact (hd y (h0.trans hy.1)).differentiableAt.differentiableWithinAt
      · have y0 := h0.trans hy.1
        rw [(hd y y0).deriv]
        refine div_nonpos_of_nonpos_of_nonneg ?_ y0.le
        have : 0 ≤ (2 * y - 1) * (4 * c * y - 1) :=
          mul_nonneg (by linarith [hy.1]) (by nlinarith [hy.1])
        linarith
    have := anti ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ h1
    rwa [m1] at this

/-- h(p) ≥ 4 (log 2) p (1 - p), in homogeneous form. -/
lemma spread_le_eta {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4 * Real.log 2 * spread x y ≤ eta x y := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [spread, eta]
  rcases hy.eq_or_lt with rfl | hy
  · simp [spread, eta]
  have r0 : 0 < x + y := by positivity
  have a := log_tangent (x := x / (x + y)) (by positivity) (div_le_one_of_le₀ (by linarith) r0.le)
  have b := log_tangent (x := y / (x + y)) (by positivity) (div_le_one_of_le₀ (by linarith) r0.le)
  rw [eta_eq hx.le hy.le]
  have a' := mul_le_mul_of_nonneg_left a hx.le
  have b' := mul_le_mul_of_nonneg_left b hy.le
  have e : 4 * Real.log 2 * spread x y =
      x * ((1 - x / (x + y)) * (2 - 4 * (1 - Real.log 2) * (x / (x + y)))) +
      y * ((1 - y / (x + y)) * (2 - 4 * (1 - Real.log 2) * (y / (x + y)))) := by
    rw [spread]; field_simp; ring
  rw [e]
  linarith

/-! ## Reading the layers -/

lemma obs_layer {g : ℝ → ℝ → ℝ} (hg : Hom g) {k n w : ℕ}
    {K : Matrix (Fin (k + k + n) ⊕ Unit) (Fin (k + k + n) ⊕ Unit) ℝ} (hK : Contr K) (h : w ≤ n)
    (h' : k + k + w ≤ k + k + n) :
    Obs g K (near h') (Sum.inr ()) = ∑ s : Fin k ⊕ Fin k → Bool,
      mass (K.submatrix (place k n) (place k n)).toBlocks₁₁ s *
        Obs g (schur (K.submatrix (place k n) (place k n)) s) (near h) (Sum.inr ()) := by
  rw [← obs_chain hg (hK.sub (place k n).injective) (near_inj h), obs_sub]
  let E : (Fin k ⊕ Fin k) ⊕ Fin w ≃ Fin (k + k + w) :=
    (finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv
  have : place k n ∘ Sum.map id (near h) = near h' ∘ E := by
    ext1 (i | i)
    · change Sum.inl _ = Sum.inl _
      congr 1
    · change Sum.inl _ = Sum.inl _
      congr 1
  rw [this, obs_equiv]
  rfl

lemma zero_proj {V : Type*} [Fintype V] [DecidableEq V] : Proj (0 : Matrix V V ℝ) :=
  ⟨by simp, by simp⟩

lemma ext_kernel {k n : ℕ} {A : Matrix (Fin n ⊕ Unit) (Fin k ⊕ Unit) ℝ}
    {L : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (h : Ext k n A L)
    {P : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ} (hP : Proj P) : Proj (A * P * Aᵀ + L) :=
  hP.extend h.iso h.proj h.orth

/-- Display (15): t layers with rotations fixed in advance keep the fraction (k/(k+3))^t of the
    variance, for a whole family of states. -/
theorem chain_bound (k t : ℕ) : ∀ (w : ℕ) (_ : w = t * (k + k)) (S : Type) [Fintype S] (ω : S → ℝ)
    (P : S → Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ), (∀ a, 0 ≤ ω a) → (∀ a, Proj (P a)) →
    ∃ (n : ℕ) (h : w ≤ n) (A : Matrix (Fin n ⊕ Unit) (Fin k ⊕ Unit) ℝ)
      (L : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ), Ext k n A L ∧
      ((k : ℝ) / (k + 3)) ^ t * ∑ a, ω a * var (P a) ≤
        ∑ a, ω a * Obs spread (A * P a * Aᵀ + L) (near h) (Sum.inr ()) := by
  induction t with
  | zero =>
    intro w e S _ ω P _ _
    obtain rfl : w = 0 := by simpa using e
    refine ⟨k, Nat.zero_le _, 1, 0, ext_base k, ?_⟩
    rw [pow_zero, one_mul]
    refine sum_le_sum fun a _ => le_of_eq ?_
    rw [obs_empty]
    simp [spread, var]
  | succ t ih =>
    intro w e S _ ω P hω hP
    obtain ⟨w', rfl⟩ : ∃ w', w = k + k + w' := ⟨t * (k + k), by rw [e]; ring⟩
    have e' : w' = t * (k + k) := by rw [Nat.succ_mul] at e; omega
    obtain ⟨U, hU⟩ := one_rotation (J := Fin k) hω hP
    let p (a : S × (Fin k ⊕ Fin k → Bool)) : ℝ := pdet (small (P a.1) U).toBlocks₁₁ a.2
    have p0 (a) : 0 ≤ p a := (small_proj (hP a.1) U).contr.layer.mass_nonneg a.2
    let P' (a : S × (Fin k ⊕ Fin k → Bool)) : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ :=
      if p a = 0 then 0 else schur (small (P a.1) U) a.2
    have hP' (a) : Proj (P' a) := by
      by_cases h : p a = 0
      · simp only [P', h, ite_true]; exact zero_proj
      · simp only [P', h, ite_false]; exact (small_proj (hP a.1) U).schur h
    obtain ⟨n, h, A, L, hE, hb⟩ := ih w' e' (S × (Fin k ⊕ Fin k → Bool))
      (fun a => ω a.1 * p a) P' (fun a => mul_nonneg (hω a.1) (p0 a)) hP'
    refine ⟨k + k + n, by omega, _, _, hE.step U, ?_⟩
    have l : ∑ a, ω a * after (P a) U = ∑ a : S × (Fin k ⊕ Fin k → Bool), ω a.1 * p a * var (P' a) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      rw [after, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      by_cases h : p (a, s) = 0
      · have : pdet (small (P a) U).toBlocks₁₁ s = 0 := h
        rw [this, h]; ring
      · simp only [P', h, ite_false, p]; ring
    have r (a : S) : Obs spread ((stepA A U).submatrix (place k n).symm id * P a *
        ((stepA A U).submatrix (place k n).symm id)ᵀ +
        (stepL A L U).submatrix (place k n).symm (place k n).symm)
        (near (show k + k + w' ≤ k + k + n by omega)) (Sum.inr ()) =
        ∑ s, p (a, s) * Obs spread (A * P' (a, s) * Aᵀ + L) (near h) (Sum.inr ()) := by
      rw [obs_layer spread_hom (ext_kernel (hE.step U) (hP a)).contr h]
      have m : (((stepA A U).submatrix (place k n).symm id * P a *
          ((stepA A U).submatrix (place k n).symm id)ᵀ +
          (stepL A L U).submatrix (place k n).symm (place k n).symm).submatrix (place k n)
            (place k n)) = stepA A U * P a * (stepA A U)ᵀ + stepL A L U := by
        ext i j
        simp only [submatrix_apply, Matrix.add_apply, Matrix.mul_apply, transpose_apply, id,
          Equiv.symm_apply_apply]
      rw [m]
      refine sum_congr rfl fun s _ => ?_
      have q : mass (stepA A U * P a * (stepA A U)ᵀ + stepL A L U).toBlocks₁₁ s = p (a, s) := by
        rw [step_kernel, toBlocks_fromBlocks₁₁]; rfl
      rw [q]
      by_cases h0 : p (a, s) = 0
      · rw [h0, zero_mul, zero_mul]
      · simp only [P', h0, ite_false]
        rw [step_schur]
    rw [← l, Fintype.sum_prod_type] at hb
    rw [Fintype.card_fin] at hU
    refine le_trans ?_ (hb.trans (le_of_eq ?_))
    · rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hU (by positivity)
    · refine sum_congr rfl fun a _ => ?_
      rw [r, mul_sum]
      exact sum_congr rfl fun s _ => mul_assoc _ _ _

/-! ## The start: one fair pair -/

def pair (k : ℕ) (hk : 0 < k) : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ :=
  (1 / 2 : ℝ) • vecMulVec (Sum.elim (Pi.single ⟨0, hk⟩ 1) fun _ => 1)
    (Sum.elim (Pi.single ⟨0, hk⟩ 1) fun _ => 1)

lemma pair_proj (k : ℕ) (hk : 0 < k) : Proj (pair k hk) := by
  constructor
  · rw [pair, transpose_smul, transpose_vecMulVec]
  · have : (Sum.elim (Pi.single ⟨0, hk⟩ 1) fun _ => 1 : Fin k ⊕ Unit → ℝ) ⬝ᵥ
        (Sum.elim (Pi.single ⟨0, hk⟩ 1) fun _ => 1) = 2 := by
      rw [sumElim_dotProduct_sumElim]
      simp [dotProduct, Pi.single_apply]; norm_num
    rw [pair, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, this, vecMulVec_smul,
      smul_smul, smul_smul]
    norm_num

lemma pair_var (k : ℕ) (hk : 0 < k) : var (pair k hk) = 1 / 4 := by
  simp [var, pair, vecMulVec_apply]; norm_num

/-! ## The whole past determines the target -/

lemma obs_zero {n : ℕ} {K : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (hK : Proj K) :
    Obs eta K (near le_rfl) (Sum.inr ()) = 0 := by
  rw [obs_all]
  refine sum_eq_zero fun w _ => ?_
  rw [hK.contr.mass_chain, hK.contr.mass_chain]
  by_cases h : mass K.toBlocks₁₁ w = 0
  · rw [h, zero_mul, zero_mul]; simp [eta]
  · rw [eta_hom _ _ _ (hK.contr.layer.mass_nonneg w), mass_unit, mass_unit]
    have i := congrFun (congrFun (hK.schur h).idem ()) ()
    rw [Matrix.mul_apply, univ_unique, sum_singleton] at i
    have : schur K w () () = 0 ∨ schur K w () () = 1 := by
      have : schur K w () () * (schur K w () () - 1) = 0 := by
        rw [mul_sub_one, sub_eq_zero]; exact i
      rcases mul_eq_zero.mp this with q | q
      · exact Or.inl q
      · exact Or.inr (sub_eq_zero.mp q)
    rcases this with q | q <;> simp [q, eta]

/-! ## The process -/

lemma mass_map {V : Type*} [Fintype V] [DecidableEq V] (K : Matrix V V ℝ) (s : V → Bool) :
    mass (K.map Complex.ofReal) s = mass K s := by
  have := pdet_map Complex.ofRealHom K s
  rw [mass, show K.map Complex.ofReal = K.map Complex.ofRealHom from rfl, this]
  exact Complex.ofReal_re _

lemma obs_map {n w : ℕ} (g : ℝ → ℝ → ℝ) (K : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)
    (f : Fin w → Fin n ⊕ Unit) :
    Obs g (K.map Complex.ofReal) f (Sum.inr ()) = Obs g K f (Sum.inr ()) := by
  simp only [Obs, submatrix_map, mass_map]

open scoped MatrixOrder in
/-- A real positive semidefinite matrix is a square. -/
lemma real_square {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ} (hM : M.PosSemidef) :
    ∃ B : Matrix V V ℝ, M = Bᴴ * B := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg

lemma contr_map {V : Type*} [Fintype V] [DecidableEq V] {K : Matrix V V ℝ} (h : Contr K) :
    Contr (K.map Complex.ofReal) := by
  have pm {M : Matrix V V ℝ} (hM : M.PosSemidef) : (M.map Complex.ofReal).PosSemidef := by
    obtain ⟨B, rfl⟩ := real_square hM
    have : (Bᴴ * B).map Complex.ofReal =
        (B.map Complex.ofReal)ᴴ * B.map Complex.ofReal := by
      ext i j
      simp [Matrix.mul_apply]
    rw [this]
    exact posSemidef_conjTranspose_mul_self _
  refine ⟨pm h.pos, ?_⟩
  have := pm h.co
  convert this using 1
  ext i j
  simp [Matrix.one_apply, apply_ite Complex.ofReal]

/-- A kernel on the sites counted from the target gives a process on an interval, and the loss at
    the last site is the difference of two averages. -/
lemma on_line {b n w : ℕ} {K : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (hK : Contr K)
    (hb : Banded b K) (hw : w ≤ n) :
    ∃ (E : Fin n ⊕ Unit ≃ Fin (n + 1)) (μ : Measure (Fin (n + 1) → Bool)) (i : Fin (n + 1)),
      IsKernel b ((K.submatrix E.symm E.symm).map Complex.ofReal) ∧
      IsDPP μ ((K.submatrix E.symm E.symm).map Complex.ofReal) ∧
      Obs eta K (near hw) (Sum.inr ()) - Obs eta K (near le_rfl) (Sum.inr ()) = loss μ i w := by
  let i : Fin (n + 1) := Fin.last n
  have inj : Function.Injective (back i) := back_inj i
  let E : Fin n ⊕ Unit ≃ Fin (n + 1) := Equiv.ofBijective (back i)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, by simp⟩)
  have E1 (d : Fin n) : ((E (Sum.inl d) : Fin (n + 1)) : ℕ) = n - 1 - d := rfl
  have E2 : ((E (Sum.inr ()) : Fin (n + 1)) : ℕ) = n := rfl
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := K.submatrix E.symm E.symm
  have QE : Q.submatrix E E = K := by ext a c; simp [Q]
  have cQ : Contr (Q.map Complex.ofReal) := contr_map (hK.sub E.symm.injective)
  have hk : IsKernel b (Q.map Complex.ofReal) := by
    refine ⟨cQ.pos, cQ.co, fun x y hxy => ?_⟩
    obtain ⟨x, rfl⟩ := E.surjective x
    obtain ⟨y, rfl⟩ := E.surjective y
    rw [lt_abs] at hxy
    rw [map_apply, show Q (E x) (E y) = K x y by simp [Q]]
    have : K x y = 0 := by
      rcases x with x | x <;> rcases y with y | y
      · rw [E1, E1] at hxy
        exact hb.far x y (by omega)
      · rw [E1, show y = () from rfl, E2] at hxy
        exact hb.col x (by omega)
      · rw [E1, show x = () from rfl, E2] at hxy
        exact hb.row y (by omega)
      · rw [show x = y from rfl] at hxy; omega
    rw [this, Complex.ofReal_zero]
  obtain ⟨μ, hμ, -⟩ := existsUnique_dpp cQ
  refine ⟨E, μ, i, hk, hμ, ?_⟩
  have m : (Q.map Complex.ofReal).submatrix (back i) (back i) = K.map Complex.ofReal := by
    rw [submatrix_map]
    exact congrArg (fun M => M.map Complex.ofReal) QE
  have l := hμ.loss_eq i (w := w) hw
  rw [m] at l
  rw [l, ← obs_map eta K (near hw), ← obs_map eta K (near (w := n) le_rfl)]
  rfl

/-- For a projection the whole past costs nothing. -/
lemma realize {b n w : ℕ} {K : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (hK : Proj K)
    (hb : Banded b K) (hw : w ≤ n) :
    Obs eta K (near hw) (Sum.inr ()) ∈ projectionLosses b w := by
  obtain ⟨E, μ, i, hk, hμ, l⟩ := on_line hK.contr hb hw
  rw [obs_zero hK, sub_zero] at l
  exact ⟨n + 1, K.submatrix E.symm E.symm, μ, i, by rw [transpose_submatrix, hK.symm],
    by rw [submatrix_mul_equiv, hK.idem], hk, hμ, l⟩

lemma Ext.banded {b k n : ℕ} (hb : 4 * k ≤ b + 1) (_ : 0 < k)
    {A : Matrix (Fin n ⊕ Unit) (Fin k ⊕ Unit) ℝ}
    {L : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (h : Ext k n A L)
    {P : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ} (hP : Proj P) : Banded b (A * P * Aᵀ + L) := by
  have sy := (ext_kernel h hP).symm
  set K := A * P * Aᵀ + L with hK
  have s (x y) : K x y = K y x := congrFun (congrFun sy y) x
  have a (i : Fin n) (hi : k + k ≤ i) (y) : K (Sum.inl i) y = L (Sum.inl i) y := by
    rw [hK, Matrix.add_apply, Matrix.mul_assoc, Matrix.mul_apply,
      sum_eq_zero fun x _ => by rw [h.zero_row hi, zero_mul], zero_add]
  have Ls (x y) : L x y = L y x := congrFun (congrFun h.proj.symm y) x
  have c (i : Fin n) (hi : b ≤ i) : K (Sum.inl i) (Sum.inr ()) = 0 := by
    rw [a i (by omega), Ls, h.target]
  refine ⟨fun i j hij => ?_, c, fun i hi => by rw [s, c i hi]⟩
  rcases hij with q | q
  · rw [s, a j (by omega), Ls, h.band i j (by omega)]
  · rw [a i (by omega), Ls, h.band j i (by omega)]

/-- Stage 2. -/
theorem lowerProjection : LowerProjection := by
  intro b w k hb hk
  have k0 : 0 < k := by omega
  set t := ⌈(w : ℝ) / (2 * k)⌉₊ with ht
  have wt : w ≤ t * (k + k) := by
    have k0' : (0:ℝ) < 2 * k := by positivity
    have := Nat.le_ceil ((w : ℝ) / (2 * k))
    rw [← ht, div_le_iff₀ k0'] at this
    have : (w:ℝ) ≤ ((t * (k + k) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨n, h, A, L, hE, hb'⟩ := chain_bound k t _ rfl Unit (fun _ => 1) (fun _ => pair k k0)
    (fun _ => zero_le_one) fun _ => pair_proj k k0
  have hK := ext_kernel hE (pair_proj k k0)
  refine ⟨_, realize hK (hE.banded (by omega) k0 (pair_proj k k0)) (wt.trans h), ?_⟩
  simp only [univ_unique, sum_singleton, one_mul, pair_var] at hb'
  have m : Obs eta (A * pair k k0 * Aᵀ + L) (near h) (Sum.inr ()) ≤
      Obs eta (A * pair k k0 * Aᵀ + L) (near (wt.trans h)) (Sum.inr ()) :=
    near_mono eta_persp wt h hK.contr
  refine le_trans ?_ m
  have s : 4 * Real.log 2 * Obs spread (A * pair k k0 * Aᵀ + L) (near h) (Sum.inr ()) ≤
      Obs eta (A * pair k k0 * Aᵀ + L) (near h) (Sum.inr ()) := by
    rw [Obs, Obs, mul_sum]
    exact sum_le_sum fun s _ => spread_le_eta ((hK.contr.sub (near_inj h)).mass_nonneg _)
      ((hK.contr.sub (near_inj h)).mass_nonneg _)
  refine le_trans ?_ s
  have l0 : 0 ≤ 4 * Real.log 2 := by positivity
  have := mul_le_mul_of_nonneg_left hb' l0
  linarith

end Bandwidth
