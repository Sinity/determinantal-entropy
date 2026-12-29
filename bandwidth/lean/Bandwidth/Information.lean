-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Bandwidth.Transport
import Bandwidth.Entropy

/-! # Turning the norm into information

Sites are numbered by their distance from the target, `Fin n ⊕ Unit` with the target last. The
variance of the prediction is at most the squared length of the target column, and the information
at most twice that length. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Bandwidth
open Finset Matrix
open scoped ComplexOrder

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable {𝕜 : Type*} [RCLike 𝕜]

/-! ## Reading the first b sites -/

/-- The nearest b sites, the other ones and the target. -/
def first (b n : ℕ) : Fin b ⊕ (Fin n ⊕ Unit) ≃ Fin (b + n) ⊕ Unit :=
  (Equiv.sumAssoc _ _ _).symm.trans (finSumFinEquiv.sumCongr (Equiv.refl _))

/-- The nearest w of n sites. -/
def near {w n : ℕ} (h : w ≤ n) : Fin w → Fin n ⊕ Unit := fun j => Sum.inl (Fin.castLE h j)

lemma near_inj {w n : ℕ} (h : w ≤ n) :
    Function.Injective (site (near h) (Sum.inr () : Fin n ⊕ Unit)) := by
  rintro (i | i) (j | j) q
  · have q : (Sum.inl (Fin.castLE h i) : Fin n ⊕ Unit) = Sum.inl (Fin.castLE h j) := q
    rw [Sum.inl.injEq, Fin.castLE_inj] at q
    rw [q]
  · exact absurd q (by simp [site, near])
  · exact absurd q (by simp [site, near])
  · rfl

lemma obs_read {g : ℝ → ℝ → ℝ} (hg : Hom g) {b n w : ℕ}
    {K : Matrix (Fin (b + n) ⊕ Unit) (Fin (b + n) ⊕ Unit) 𝕜} (hK : Contr K) (h : w ≤ n)
    (h' : b + w ≤ b + n) :
    Obs g K (near h') (Sum.inr ()) = ∑ s : Fin b → Bool,
      mass (K.submatrix (first b n) (first b n)).toBlocks₁₁ s *
        Obs g (schur (K.submatrix (first b n) (first b n)) s) (near h) (Sum.inr ()) := by
  rw [← obs_chain hg (hK.sub (first b n).injective) (near_inj h), obs_sub]
  have : first b n ∘ Sum.map id (near h) = near h' ∘ finSumFinEquiv := by
    ext1 (i | i)
    · change Sum.inl (finSumFinEquiv (Sum.inl i)) = Sum.inl _
      congr 1
    · change Sum.inl (finSumFinEquiv (Sum.inr _)) = Sum.inl _
      congr 1
  rw [this, obs_equiv]
  rfl

/-! ## The second moment of the prediction -/

lemma col_sq {K : Matrix V V 𝕜} (hK : Contr K) (i : V) : ∑ v, ‖K v i‖ ^ 2 ≤ RCLike.re (K i i) := by
  have h := hK.herm
  have e : K - K * K = Kᴴ * (1 - K) * K + (1 - K)ᴴ * K * (1 - K) := by
    rw [h.eq, hK.co.isHermitian.eq]; noncomm_ring
  have p : (K - K * K).PosSemidef := by
    rw [e]
    exact (hK.co.conjTranspose_mul_mul_same K).add (hK.pos.conjTranspose_mul_mul_same (1 - K))
  have := p.diag_nonneg (i := i)
  have f : (K * K) i i = ((∑ v, ‖K v i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [Matrix.mul_apply, RCLike.ofReal_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← h.apply i v, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  have q : K i i = ((RCLike.re (K i i) : ℝ) : 𝕜) := (RCLike.conj_eq_iff_re.mp (h.apply i i)).symm
  rw [Matrix.sub_apply, f, q, ← RCLike.ofReal_sub] at this
  linarith [RCLike.ofReal_nonneg.mp this]

lemma two_point {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (y w : 𝕜) :
    q * ‖y - w * (q⁻¹ : ℝ)‖ ^ 2 + (1 - q) * ‖y - w * ((-(1 - q)⁻¹ : ℝ) : 𝕜)‖ ^ 2 =
      ‖y‖ ^ 2 + ‖w‖ ^ 2 / (q * (1 - q)) := by
  have : 1 - q ≠ 0 := by linarith
  simp only [RCLike.norm_sq_eq_def, map_sub, RCLike.re_mul_ofReal, RCLike.im_mul_ofReal]
  field_simp
  ring

lemma diag_real {K : Matrix V V 𝕜} (hK : K.IsHermitian) (v : V) :
    K v v = ((RCLike.re (K v v) : ℝ) : 𝕜) := (RCLike.conj_eq_iff_re.mp (hK.apply v v)).symm

/-- Probabilities of one bit. -/
lemma mass_site (K : Matrix (Fin 1 ⊕ V) (Fin 1 ⊕ V) 𝕜) (c : Bool) :
    mass K.toBlocks₁₁ (fun _ => c) = if c then RCLike.re (K (Sum.inl 0) (Sum.inl 0)) else
      1 - RCLike.re (K (Sum.inl 0) (Sum.inl 0)) := by
  cases c <;> simp [mass, pdet, pattern, row, toBlocks₁₁]

/-- The kernel after one site is read. -/
lemma schur_site {K : Matrix (Fin 1 ⊕ V) (Fin 1 ⊕ V) 𝕜} (hK : K.IsHermitian) (c : Bool) (v o : V) :
    schur K (fun _ => c) v o = K (Sum.inr v) (Sum.inr o) -
      K (Sum.inr v) (Sum.inl 0) * K (Sum.inl 0) (Sum.inr o) *
        (((RCLike.re (K (Sum.inl 0) (Sum.inl 0)) - if c then 0 else 1)⁻¹ : ℝ) : 𝕜) := by
  set q := RCLike.re (K (Sum.inl 0) (Sum.inl 0)) with hq
  have qr : K (Sum.inl 0) (Sum.inl 0) = (q : 𝕜) := diag_real hK _
  have : (K.toBlocks₁₁ - zeros (fun _ => c) : Matrix (Fin 1) (Fin 1) 𝕜)⁻¹ 0 0 =
      (((q - if c then 0 else 1)⁻¹ : ℝ) : 𝕜) := by
    have e : (K.toBlocks₁₁ - zeros (fun _ => c) : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 =
        ((q - if c then 0 else 1 : ℝ) : 𝕜) := by
      cases c <;> simp [toBlocks₁₁, zeros, qr]
    rw [Matrix.inv_def, adjugate_fin_one, Matrix.smul_apply, det_fin_one, e]
    simp
  rw [schur, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply,
    Fin.sum_univ_one, this]
  simp only [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, of_apply]
  ring

lemma sum_site (f : (Fin 1 → Bool) → ℝ) :
    ∑ s, f s = f (fun _ => true) + f (fun _ => false) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun c => f fun _ => c) fun s => by
      have : s = fun _ => s 0 := by ext i; rw [Subsingleton.elim i 0]
      conv_lhs => rw [this]
      rfl, Fintype.sum_bool]

/-- Reading one site does not increase the expected squared length of a column. -/
lemma one_site {K : Matrix (Fin 1 ⊕ V) (Fin 1 ⊕ V) 𝕜} (hK : Contr K) (o : V) :
    ∑ s : Fin 1 → Bool, mass K.toBlocks₁₁ s * ∑ v, ‖schur K s v o‖ ^ 2 ≤
      ∑ v, ‖K v (Sum.inr o)‖ ^ 2 := by
  set q := RCLike.re (K (Sum.inl 0) (Sum.inl 0)) with hq
  have qr : K (Sum.inl 0) (Sum.inl 0) = (q : 𝕜) :=
    (RCLike.conj_eq_iff_re.mp (hK.herm.apply _ _)).symm
  let k : V → 𝕜 := fun v => K (Sum.inr v) (Sum.inl 0)
  let z := K (Sum.inl 0) (Sum.inr o)
  have hk : q ^ 2 + ∑ v, ‖k v‖ ^ 2 ≤ q := by
    have := col_sq hK (Sum.inl 0)
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, qr, RCLike.norm_ofReal, sq_abs, RCLike.ofReal_re]
      at this
    exact this
  have hz : ‖z‖ ^ 2 ≤ ∑ v, ‖k v‖ ^ 2 := by
    have : ‖z‖ = ‖k o‖ := by
      simp only [z, k]
      rw [← hK.herm.apply, norm_star]
    rw [this]
    exact single_le_sum (f := fun v => ‖k v‖ ^ 2) (fun v _ => sq_nonneg _) (mem_univ o)
  have sc := fun (c : Bool) (v : V) => schur_site hK.herm c v o
  rw [sum_site, mass_site, mass_site, Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [sc, ite_true, Bool.false_eq_true, ite_false, sub_zero, ← hq]
  change q * ∑ v, ‖_ - k v * z * _‖ ^ 2 + (1 - q) * ∑ v, ‖_ - k v * z * _‖ ^ 2 ≤ _
  have q0 : 0 ≤ q := le_trans (add_nonneg (sq_nonneg _) (sum_nonneg fun v _ => sq_nonneg _)) hk
  have q1 : q ≤ 1 := by
    have : 0 ≤ ∑ v, ‖k v‖ ^ 2 := sum_nonneg fun v _ => sq_nonneg _
    nlinarith
  by_cases h : q = 0 ∨ q = 1
  · have k0 : ∑ v, ‖k v‖ ^ 2 ≤ 0 := by rcases h with h | h <;> rw [h] at hk <;> linarith
    have z0 : z = 0 := by
      have := hz.trans k0
      have : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
      exact norm_eq_zero.mp this
    simp only [z0, mul_zero, zero_mul, sub_zero]
    have := sq_nonneg ‖K (Sum.inl 0) (Sum.inr o)‖
    linarith
  · rw [not_or] at h
    have p0 : 0 < q := lt_of_le_of_ne q0 (Ne.symm h.1)
    have p1 : q < 1 := lt_of_le_of_ne q1 h.2
    have i1 : (q - 1)⁻¹ = -(1 - q)⁻¹ := by rw [neg_inv, neg_sub]
    rw [i1, mul_sum, mul_sum, ← sum_add_distrib]
    simp only [two_point p0 p1, sum_add_distrib, ← sum_div, norm_mul, mul_pow, ← sum_mul]
    have pp : 0 < q * (1 - q) := mul_pos p0 (by linarith)
    have : (∑ v, ‖k v‖ ^ 2) * ‖z‖ ^ 2 / (q * (1 - q)) ≤ ‖z‖ ^ 2 := by
      rw [div_le_iff₀ pp, mul_comm (‖z‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    change _ ≤ ‖z‖ ^ 2 + _
    linarith

/-- The second moment of the prediction is at most p² + |x|². -/
theorem second_le (n : ℕ) : ∀ K : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜, Contr K →
    Obs second K (near le_rfl) (Sum.inr ()) ≤ ∑ v, ‖K v (Sum.inr ())‖ ^ 2 := by
  induction n with
  | zero =>
    intro K hK
    rw [obs_empty, Fintype.sum_sum_type]
    have : K (Sum.inr ()) (Sum.inr ()) = ((RCLike.re (K (Sum.inr ()) (Sum.inr ())) : ℝ) : 𝕜) :=
      (RCLike.conj_eq_iff_re.mp (hK.herm.apply _ _)).symm
    simp only [univ_eq_empty, sum_empty, zero_add, univ_unique, sum_singleton]
    rw [second, add_sub_cancel, div_one]
    conv_rhs => rw [show (default : Unit) = () from rfl, this, RCLike.norm_ofReal, sq_abs]
  | succ n ih =>
    rw [Nat.add_comm n 1]
    intro K hK
    have hK' := hK.sub (first 1 n).injective
    rw [obs_read second_hom hK le_rfl]
    refine le_trans (sum_le_sum fun s _ => ?_) ((one_site hK' (Sum.inr ())).trans (le_of_eq ?_))
    · by_cases h : mass (K.submatrix (first 1 n) (first 1 n)).toBlocks₁₁ s = 0
      · rw [h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (ih _ (hK'.schur (pdet_ne hK'.layer.herm h)))
          (hK'.layer.mass_nonneg s)
    · exact Fintype.sum_equiv (first 1 n) _ _ fun v => rfl

/-! ## The information -/

lemma mass_target (M : Matrix (S ⊕ Unit) (S ⊕ Unit) 𝕜) (z : Bool) :
    ∑ w : S → Bool, mass M (Sum.elim w fun _ => z) =
      if z then RCLike.re (M (Sum.inr ()) (Sum.inr ())) else
        1 - RCLike.re (M (Sum.inr ()) (Sum.inr ())) := by
  let E := Equiv.sumComm Unit S
  have : ∀ w : S → Bool, mass M (Sum.elim w fun _ => z) =
      mass (M.submatrix E E) (Sum.elim (fun _ => z) w) := fun w => by
    rw [← mass_equiv E]
    congr 1
    ext (i | i) <;> rfl
  simp only [this, mass_marginal_inl]
  exact mass_unit _ z

lemma obs_all {n : ℕ} (g : ℝ → ℝ → ℝ) (K : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜) :
    Obs g K (near le_rfl) (Sum.inr ()) = ∑ w : Fin n → Bool,
      g (mass K (Sum.elim w fun _ => true)) (mass K (Sum.elim w fun _ => false)) := by
  have : site (near le_rfl) (Sum.inr () : Fin n ⊕ Unit) = id := by ext (i | i) <;> rfl
  rw [Obs, this, submatrix_id_id]

/-- The information about the target from all sites is at most twice the length of its column. -/
theorem information_le {n : ℕ} {K : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) 𝕜} (hK : Contr K) :
    eta (RCLike.re (K (Sum.inr ()) (Sum.inr ()))) (1 - RCLike.re (K (Sum.inr ()) (Sum.inr ()))) -
      Obs eta K (near le_rfl) (Sum.inr ()) ≤ 2 * nrm fun i => K (Sum.inl i) (Sum.inr ()) := by
  have h := second_le n K hK
  rw [obs_all] at h ⊢
  refine information (fun w => hK.mass_nonneg _) (fun w => hK.mass_nonneg _) (mass_target K true)
    (mass_target K false) (nrm_nonneg _) (h.trans (le_of_eq ?_))
  have : K (Sum.inr ()) (Sum.inr ()) = ((RCLike.re (K (Sum.inr ()) (Sum.inr ())) : ℝ) : 𝕜) :=
    (RCLike.conj_eq_iff_re.mp (hK.herm.apply _ _)).symm
  rw [Fintype.sum_sum_type, nrm_sq, add_comm]
  congr 1
  simp only [univ_unique, sum_singleton]
  conv_lhs => rw [show (default : Unit) = () from rfl, this, RCLike.norm_ofReal, sq_abs]

end Bandwidth
