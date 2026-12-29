-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Bandwidth.Count
import Bandwidth.Affinity
import Bandwidth.Numbers
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Transporting a vector by changing the law

Displays (4) to (10). The condition uu* ≤ a² H is written as positivity of the bordered matrix
with blocks H, u, u*, a². Reading a layer of m sites lowers the expected cost of a vector supported
on that layer by the factor ρ_m. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Bandwidth
open Finset Matrix
open scoped ComplexOrder

variable {Q D V : Type*} [Fintype Q] [DecidableEq Q] [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V]
variable {𝕜 : Type*} [RCLike 𝕜]

/-! ## Euclidean length -/

def nrm (x : V → 𝕜) : ℝ := ‖WithLp.toLp 2 x‖

lemma nrm_nonneg (x : V → 𝕜) : 0 ≤ nrm x := norm_nonneg _

lemma nrm_sq (x : V → 𝕜) : nrm x ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [nrm, EuclideanSpace.norm_sq_eq]

lemma nrm_add (x y : V → 𝕜) : nrm (x + y) ≤ nrm x + nrm y := by
  rw [nrm, WithLp.toLp_add]; exact norm_add_le _ _

lemma dot_self (x : V → 𝕜) : star x ⬝ᵥ x = ((nrm x ^ 2 : ℝ) : 𝕜) := by
  rw [nrm_sq, dotProduct, RCLike.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]

/-! ## Bordered matrices -/

def border (H : Matrix V V 𝕜) (u : V → 𝕜) (α : ℝ) : Matrix (V ⊕ Unit) (V ⊕ Unit) 𝕜 :=
  fromBlocks H (replicateCol Unit u) (replicateRow Unit (star u)) (of fun _ _ => (α : 𝕜))

/-- The vector after the word s on the layer Q. -/
def push (H : Matrix (Q ⊕ D) (Q ⊕ D) 𝕜) (s : Q → Bool) (u : Q ⊕ D → 𝕜) : D → 𝕜 :=
  fun d => u (Sum.inr d) -
    (H.toBlocks₂₁ *ᵥ ((H.toBlocks₁₁ - zeros s)⁻¹ *ᵥ (u ∘ Sum.inl))) d

/-- The new squared cost. -/
def cut (H : Matrix (Q ⊕ D) (Q ⊕ D) 𝕜) (s : Q → Bool) (u : Q ⊕ D → 𝕜) (α : ℝ) : ℝ :=
  α - RCLike.re (star (u ∘ Sum.inl) ⬝ᵥ (H.toBlocks₁₁ - zeros s)⁻¹ *ᵥ (u ∘ Sum.inl))

lemma core_herm {A : Matrix Q Q 𝕜} (hA : A.IsHermitian) (s : Q → Bool) :
    ((A - zeros s)⁻¹).IsHermitian := (hA.sub (zeros_herm s)).inv

lemma quad_real {N : Matrix V V 𝕜} (hN : N.IsHermitian) (u : V → 𝕜) :
    ((RCLike.re (star u ⬝ᵥ N *ᵥ u) : ℝ) : 𝕜) = star u ⬝ᵥ N *ᵥ u := by
  refine RCLike.conj_eq_iff_re.mp ?_
  rw [← RCLike.star_def, hN.star_dotProduct_mulVec_comm]

lemma border_schur {H : Matrix (Q ⊕ D) (Q ⊕ D) 𝕜} (hH : H.IsHermitian) (s : Q → Bool)
    (u : Q ⊕ D → 𝕜) (α : ℝ) :
    schur ((border H u α).submatrix (Equiv.sumAssoc Q D Unit).symm (Equiv.sumAssoc Q D Unit).symm) s
      = border (schur H s) (push H s u) (cut H s u α) := by
  set M := (border H u α).submatrix (Equiv.sumAssoc Q D Unit).symm (Equiv.sumAssoc Q D Unit).symm
  have a : M.toBlocks₁₁ = H.toBlocks₁₁ := rfl
  have hN := core_herm (blocks_herm hH).1 s
  rw [schur, a, border]
  set N := (H.toBlocks₁₁ - zeros s)⁻¹ with hNN
  have h12 := (blocks_herm hH).2.2.1
  ext (i | i) (j | j)
  · simp only [Matrix.sub_apply, fromBlocks_apply₁₁, schur]
    rfl
  · simp only [Matrix.sub_apply, fromBlocks_apply₁₂, replicateCol_apply, push, ← hNN]
    rw [mulVec_mulVec]
    rfl
  · simp only [Matrix.sub_apply, fromBlocks_apply₂₁, replicateRow_apply, Pi.star_apply, push, ← hNN,
      star_sub]
    congr 1
    rw [← Pi.star_apply (H.toBlocks₂₁ *ᵥ N *ᵥ (u ∘ Sum.inl)), star_mulVec, star_mulVec, hN.eq, h12,
      vecMul_vecMul]
    rw [Matrix.mul_assoc]
    rfl
  · simp only [Matrix.sub_apply, fromBlocks_apply₂₂, of_apply, cut, ← hNN, RCLike.ofReal_sub]
    rw [quad_real hN, dotProduct_mulVec]
    congr 1

/-- The cost inequality is transported by reading a layer. -/
lemma border_push {H : Matrix (Q ⊕ D) (Q ⊕ D) 𝕜} (hH : Contr H) {s : Q → Bool}
    (h : pdet H.toBlocks₁₁ s ≠ 0) {u : Q ⊕ D → 𝕜} {α : ℝ} (hu : (border H u α).PosSemidef) :
    (border (schur H s) (push H s u) (cut H s u α)).PosSemidef := by
  rw [← border_schur hH.herm]
  exact schur_pos (hu.submatrix _) hH.layer.co h

lemma border_nonneg {H : Matrix V V 𝕜} {u : V → 𝕜} {α : ℝ} (hu : (border H u α).PosSemidef) :
    0 ≤ α := by
  have := hu.diag_nonneg (i := Sum.inr ())
  simpa [border] using this

lemma border_sub {H : Matrix V V 𝕜} {u : V → 𝕜} {α : ℝ} (hu : (border H u α).PosSemidef)
    {W : Type*} [Fintype W] [DecidableEq W] (e : W → V) :
    (border (H.submatrix e e) (u ∘ e) α).PosSemidef := by
  have := hu.submatrix (Sum.map e id : W ⊕ Unit → V ⊕ Unit)
  convert this using 1
  ext (i | i) (j | j) <;> rfl

/-- If uu* ≤ αH and H ≤ 1 then |u|² ≤ α. -/
lemma border_le {H : Matrix V V 𝕜} (h1 : (1 - H).PosSemidef) {u : V → 𝕜} {α : ℝ}
    (hu : (border H u α).PosSemidef) : nrm u ^ 2 ≤ α := by
  have a := hu.dotProduct_mulVec_nonneg (Sum.elim (-u) fun _ => 1)
  have b := h1.dotProduct_mulVec_nonneg u
  have e : star (Sum.elim (-u) fun _ : Unit => (1:𝕜)) ⬝ᵥ border H u α *ᵥ Sum.elim (-u) (fun _ => 1)
      = star u ⬝ᵥ H *ᵥ u - star u ⬝ᵥ u - star u ⬝ᵥ u + α := by
    rw [border, fromBlocks_mulVec, Function.star_sumElim, sumElim_dotProduct_sumElim]
    have r : (replicateCol Unit u *ᵥ fun _ => (1:𝕜)) = u := by ext i; simp [mulVec, dotProduct]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, r]
    simp only [mulVec_neg, dotProduct_add, dotProduct_neg, star_neg, neg_dotProduct, neg_neg]
    simp [dotProduct, mulVec]
    ring
  rw [e] at a
  rw [Matrix.sub_mulVec, one_mulVec, dotProduct_sub] at b
  have := add_nonneg a b
  rw [show star u ⬝ᵥ H *ᵥ u - star u ⬝ᵥ u - star u ⬝ᵥ u + α + (star u ⬝ᵥ u - star u ⬝ᵥ H *ᵥ u) =
    ((α - nrm u ^ 2 : ℝ) : 𝕜) by rw [RCLike.ofReal_sub, ← dot_self]; ring] at this
  have := RCLike.ofReal_nonneg.mp this
  linarith

/-! ## The two laws -/

/-- The kernel A - uu*/α. -/
def lower (A : Matrix V V 𝕜) (u : V → 𝕜) (α : ℝ) : Matrix V V 𝕜 :=
  A + vecMulVec (-((α : 𝕜)⁻¹ • u)) (star u)

lemma lower_contr {A : Matrix V V 𝕜} (hA : Contr A) {u : V → 𝕜} {α : ℝ} (h0 : 0 < α)
    (hu : (border A u α).PosSemidef) : Contr (lower A u α) := by
  have ha : (0:𝕜) < α := RCLike.ofReal_pos.mpr h0
  have e : lower A u α = A - (α : 𝕜)⁻¹ • vecMulVec u (star u) := by
    rw [lower, neg_vecMulVec, smul_vecMulVec, sub_eq_add_neg]
  constructor
  · let E : Matrix Unit Unit 𝕜 := of fun _ _ => (α : 𝕜)
    have hE : E = diagonal fun _ => (α : 𝕜) := by ext i j; simp [E]
    have pE : E.PosDef := by
      rw [hE]; exact PosDef.diagonal fun _ => ha
    have := invertibleOfIsUnitDet E ((Matrix.isUnit_iff_isUnit_det E).mp pE.isUnit)
    have b : border A u α =
        fromBlocks A (replicateCol Unit u) (replicateCol Unit u)ᴴ E := by
      rw [border, conjTranspose_replicateCol]
    rw [b, PosDef.fromBlocks₂₂ _ _ pE] at hu
    convert hu using 1
    have iE : E⁻¹ = of fun _ _ => (α : 𝕜)⁻¹ := by
      refine inv_eq_left_inv ?_
      ext i j; simp [E, Matrix.mul_apply, ha.ne']
    rw [e, iE, conjTranspose_replicateCol]
    congr 1
    ext i j
    simp [vecMulVec, Matrix.mul_apply]
    ring
  · have : 1 - lower A u α = (1 - A) + (α : 𝕜)⁻¹ • vecMulVec u (star u) := by rw [e]; abel
    rw [this]
    exact hA.co.add ((posSemidef_vecMulVec_self_star u).smul (inv_nonneg.mpr ha.le))

lemma lower_mass {A : Matrix V V 𝕜} (hA : A.IsHermitian) (u : V → 𝕜) {α : ℝ} (h0 : α ≠ 0)
    {s : V → Bool} (h : mass A s ≠ 0) : α * mass (lower A u α) s =
      mass A s * (α - RCLike.re (star u ⬝ᵥ (A - zeros s)⁻¹ *ᵥ u)) := by
  have ha : (α : 𝕜) ≠ 0 := by exact_mod_cast h0
  rw [mass, lower, pdet_rank_one _ _ _ (pdet_ne hA h), ← mass_det hA, mulVec_neg, dotProduct_neg,
    mulVec_smul, dotProduct_smul, ← quad_real (core_herm hA s), RCLike.re_ofReal_mul, smul_eq_mul]
  rw [show (1 + -((α:𝕜)⁻¹ * ((RCLike.re (star u ⬝ᵥ (A - zeros s)⁻¹ *ᵥ u) : ℝ) : 𝕜))) =
    ((1 - α⁻¹ * RCLike.re (star u ⬝ᵥ (A - zeros s)⁻¹ *ᵥ u) : ℝ) : 𝕜) by push_cast; ring,
    RCLike.ofReal_re, RCLike.ofReal_re]
  field_simp

lemma lower_trace (A : Matrix V V 𝕜) (u : V → 𝕜) (α : ℝ) :
    RCLike.re A.trace - RCLike.re (lower A u α).trace = nrm u ^ 2 / α := by
  have : (vecMulVec (-((α : 𝕜)⁻¹ • u)) (star u)).trace = -((α⁻¹ * nrm u ^ 2 : ℝ) : 𝕜) := by
    rw [trace_vecMulVec, neg_dotProduct, smul_dotProduct, dotProduct_comm, dot_self]
    push_cast; rfl
  rw [lower, trace_add, this, map_add, map_neg, RCLike.ofReal_re]
  field_simp; ring

lemma herm_trace {A : Matrix V V 𝕜} (hA : A.IsHermitian) : ((RCLike.re A.trace : ℝ) : 𝕜) = A.trace := by
  refine RCLike.conj_eq_iff_re.mp ?_
  rw [← RCLike.star_def, ← trace_conjTranspose, hA.eq]

lemma ones_cast (s : V → Bool) : ((ones s : ℝ) : 𝕜) = ones s := by
  rw [ones, RCLike.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  cases s i <;> simp [bit]

lemma mean_mass {A : Matrix V V 𝕜} (hA : A.IsHermitian) :
    ∑ s, ones s * mass A s = RCLike.re A.trace := by
  have := count_one A
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [herm_trace hA, ← this, RCLike.ofReal_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [RCLike.ofReal_mul, ones_cast, mass_det hA, mul_comm]

/-- The variance of the number of ones on m sites is at most m/4. -/
lemma var_le {A : Matrix V V 𝕜} (hA : A.IsHermitian) :
    4 * ∑ s, mass A s * ((ones s : ℝ) - RCLike.re A.trace) ^ 2 ≤ Fintype.card V := by
  have a : ((∑ s, mass A s * ((ones s : ℝ) - RCLike.re A.trace) ^ 2 : ℝ) : 𝕜) =
      A.trace - (A * A).trace := by
    rw [← variance, RCLike.ofReal_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_sub, ones_cast, mass_det hA,
      herm_trace hA]
  have b : 0 ≤ (((1 : Matrix V V 𝕜) - 2 • A)ᴴ * (1 - 2 • A)).trace :=
    (posSemidef_conjTranspose_mul_self _).trace_nonneg
  have c : (((1 : Matrix V V 𝕜) - 2 • A)ᴴ * (1 - 2 • A)).trace =
      ((Fintype.card V - 4 * ∑ s, mass A s * ((ones s : ℝ) - RCLike.re A.trace) ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_sub, RCLike.ofReal_mul, a, conjTranspose_sub, conjTranspose_one,
      conjTranspose_nsmul, hA.eq]
    have : ((1 : Matrix V V 𝕜) - 2 • A) * (1 - 2 • A) = 1 - 4 • A + 4 • (A * A) := by noncomm_ring
    rw [this, trace_add, trace_sub, trace_one, trace_smul, trace_smul]
    simp only [nsmul_eq_mul]
    push_cast; ring
  rw [c] at b
  linarith [RCLike.ofReal_nonneg.mp b]

/-- Display (5) for two determinantal laws. -/
lemma affinity {A B : Matrix V V 𝕜} (hA : Contr A) (hB : Contr B) :
    (Fintype.card V + (RCLike.re A.trace - RCLike.re B.trace) ^ 2) *
      (∑ s, √(mass A s) * √(mass B s)) ^ 2 ≤ Fintype.card V := by
  have sq (M : Matrix V V 𝕜) (hM : Contr M) (s) : √(mass M s) ^ 2 = mass M s :=
    Real.sq_sqrt (hM.mass_nonneg s)
  have me (M : Matrix V V 𝕜) (hM : Contr M) :
      Bridge.mean (fun s => √(mass M s)) ones = RCLike.re M.trace := by
    rw [Bridge.mean, ← mean_mass hM.herm]
    exact sum_congr rfl fun s _ => by rw [sq M hM]
  have va (M : Matrix V V 𝕜) (hM : Contr M) :
      4 * Bridge.variance (fun s => √(mass M s)) ones ≤ Fintype.card V := by
    refine le_trans (le_of_eq ?_) (var_le hM.herm)
    rw [Bridge.variance, me M hM]
    congr 1
    exact sum_congr rfl fun s _ => by rw [mul_pow, sq M hM, mul_comm]
  have un (M : Matrix V V 𝕜) (hM : Contr M) : ∑ s, √(mass M s) ^ 2 = 1 := by
    rw [← mass_sum M]; exact sum_congr rfl fun s _ => sq M hM s
  have := Bridge.affinity_sq _ _ ones _ (un A hA) (un B hB) (va A hA) (va B hB)
  rwa [me A hA, me B hB] at this

/-- One of the two changes of law, display (9). -/
lemma one_test {A : Matrix V V 𝕜} (hA : Contr A) {u : V → 𝕜} {a : ℝ} (h0 : 0 ≤ a)
    (hu : (border A u (a ^ 2)).PosSemidef) :
    ∃ C : ℝ, ∑ s, mass A s * √(a ^ 2 - RCLike.re (star u ⬝ᵥ (A - zeros s)⁻¹ *ᵥ u)) = a * C ∧
      (Fintype.card V * a ^ 4 + nrm u ^ 4) * C ^ 2 ≤ Fintype.card V * a ^ 4 := by
  rcases h0.eq_or_lt with rfl | h0
  · refine ⟨0, ?_, by simp⟩
    have u0 : u = 0 := by
      have := border_le hA.co hu
      have : nrm u = 0 := by nlinarith [nrm_nonneg u]
      rw [nrm, norm_eq_zero] at this
      exact congrArg WithLp.ofLp this
    subst u0
    simp
  · refine ⟨∑ s, √(mass A s) * √(mass (lower A u (a ^ 2)) s), ?_, ?_⟩
    · rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      by_cases h : mass A s = 0
      · simp [h]
      · have e := lower_mass hA.herm u (pow_ne_zero 2 h0.ne') h
        have m0 := hA.mass_nonneg s
        rw [show a * (√(mass A s) * √(mass (lower A u (a ^ 2)) s)) =
          √(mass A s) * (√(a ^ 2) * √(mass (lower A u (a ^ 2)) s)) by
            rw [Real.sqrt_sq h0.le]; ring, ← Real.sqrt_mul (sq_nonneg a), e,
          Real.sqrt_mul m0, ← mul_assoc, Real.mul_self_sqrt m0]
    · have := affinity hA (lower_contr hA (pow_pos h0 2) hu)
      rw [lower_trace] at this
      have a4 : (0:ℝ) < a ^ 4 := by positivity
      have h2 := mul_le_mul_of_nonneg_left this a4.le
      refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq (mul_comm _ _)))
      field_simp

/-! ## The cost of a vector -/

/-- x = u + v with uu* ≤ a²H, vv* ≤ c²(1 - H) and a + c ≤ r. The least r is the norm F in the
    paper. -/
def Cost (H : Matrix V V 𝕜) (x : V → 𝕜) (r : ℝ) : Prop :=
  ∃ (u v : V → 𝕜) (a c : ℝ), 0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ r ∧ x = u + v ∧
    (border H u (a ^ 2)).PosSemidef ∧ (border (1 - H) v (c ^ 2)).PosSemidef

lemma Cost.mono {H : Matrix V V 𝕜} {x : V → 𝕜} {r r' : ℝ} (h : Cost H x r) (hr : r ≤ r') :
    Cost H x r' := by
  obtain ⟨u, v, a, c, ha, hc, hac, e⟩ := h
  exact ⟨u, v, a, c, ha, hc, hac.trans hr, e⟩

/-- The lower bound in (7). -/
lemma Cost.nrm_le {H : Matrix V V 𝕜} (hH : Contr H) {x : V → 𝕜} {r : ℝ} (h : Cost H x r) :
    nrm x ≤ r := by
  obtain ⟨u, v, a, c, ha, hc, hac, rfl, hu, hv⟩ := h
  have h1 := abs_le_of_sq_le_sq' (border_le hH.co hu) ha
  have h2 := abs_le_of_sq_le_sq' (border_le hH.compl.co hv) hc
  exact (nrm_add u v).trans ((add_le_add h1.2 h2.2).trans hac)

lemma border_image {H : Matrix V V 𝕜} (hH : H.PosSemidef) (x : V → 𝕜) :
    (border H (H *ᵥ x) (RCLike.re (star x ⬝ᵥ H *ᵥ x))).PosSemidef := by
  have := hH.conjTranspose_mul_mul_same (fromCols (1 : Matrix V V 𝕜) (replicateCol Unit x))
  convert this using 1
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols,
    border]
  have a : (star x ⬝ᵥ H *ᵥ x) = ((RCLike.re (star x ⬝ᵥ H *ᵥ x) : ℝ) : 𝕜) :=
    (quad_real hH.isHermitian x).symm
  congr 1
  · simp
  · ext i j; simp [Matrix.mul_apply, mulVec, dotProduct]
  · rw [star_mulVec, hH.isHermitian.eq, Matrix.mul_one]
    ext i j; simp [Matrix.mul_apply, vecMul, dotProduct]
  · ext i j
    rw [of_apply, ← a, dotProduct_mulVec]
    simp [Matrix.mul_apply, vecMul, dotProduct]

/-- The upper bound in (7). -/
lemma cost_trial {H : Matrix V V 𝕜} (hH : Contr H) (x : V → 𝕜) : Cost H x (√2 * nrm x) := by
  have a0 : 0 ≤ RCLike.re (star x ⬝ᵥ H *ᵥ x) := border_nonneg (border_image hH.pos x)
  have c0 : 0 ≤ RCLike.re (star x ⬝ᵥ (1 - H) *ᵥ x) := border_nonneg (border_image hH.co x)
  refine ⟨H *ᵥ x, (1 - H) *ᵥ x, √(RCLike.re (star x ⬝ᵥ H *ᵥ x)),
    √(RCLike.re (star x ⬝ᵥ (1 - H) *ᵥ x)), Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_, ?_, ?_, ?_⟩
  · have e : RCLike.re (star x ⬝ᵥ H *ᵥ x) + RCLike.re (star x ⬝ᵥ (1 - H) *ᵥ x) = nrm x ^ 2 := by
      rw [← map_add, Matrix.sub_mulVec, one_mulVec, dotProduct_sub, add_sub_cancel, dot_self,
        RCLike.ofReal_re]
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg x)) |>.2
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← e]
    have h1 := Real.sq_sqrt a0
    have h2 := Real.sq_sqrt c0
    nlinarith [sq_nonneg (√(RCLike.re (star x ⬝ᵥ H *ᵥ x)) - √(RCLike.re (star x ⬝ᵥ (1 - H) *ᵥ x)))]
  · rw [← Matrix.add_mulVec, add_sub_cancel, one_mulVec]
  · rw [Real.sq_sqrt a0]; exact border_image hH.pos x
  · rw [Real.sq_sqrt c0]; exact border_image hH.co x

/-! ## One layer -/

lemma push_add (H : Matrix (Q ⊕ D) (Q ⊕ D) 𝕜) (s : Q → Bool) (u v : Q ⊕ D → 𝕜) :
    push H s (u + v) = push H s u + push H s v := by
  ext d
  have : (u + v) ∘ Sum.inl = u ∘ Sum.inl + v ∘ Sum.inl := rfl
  simp only [push, this, mulVec_add, Pi.add_apply]
  ring

lemma push_compl (H : Matrix (Q ⊕ D) (Q ⊕ D) 𝕜) (s : Q → Bool) (v : Q ⊕ D → 𝕜) :
    push (1 - H) (fun i => !s i) v = push H s v := by
  obtain ⟨a, -, c, -⟩ := compl_blocks H
  ext d
  simp only [push, a, c, core_compl, neg_mulVec, mulVec_neg, neg_neg]

/-- Display (10). If x is supported on the layer Q, reading Q lowers its expected cost by the
    factor ρ_m, m = |Q|. -/
theorem layer {H : Matrix (Q ⊕ D) (Q ⊕ D) 𝕜} (hH : Contr H) (hm : 1 ≤ Fintype.card Q)
    {x : Q ⊕ D → 𝕜} (hx : ∀ d, x (Sum.inr d) = 0) {r : ℝ} (h : Cost H x r) :
    ∃ r' : (Q → Bool) → ℝ, (∀ s, mass H.toBlocks₁₁ s ≠ 0 →
      Cost (schur H s) (push H s x) (r' s)) ∧
      ∑ s, mass H.toBlocks₁₁ s * r' s ≤ ρ (Fintype.card Q) * r := by
  obtain ⟨u, v, a, c, ha, hc, hac, hxr, e, hu, hv⟩ : ∃ (u v : Q ⊕ D → 𝕜) (a c : ℝ), 0 ≤ a ∧ 0 ≤ c ∧
      a + c ≤ r ∧ a + c ≤ √2 * nrm x ∧ x = u + v ∧ (border H u (a ^ 2)).PosSemidef ∧
      (border (1 - H) v (c ^ 2)).PosSemidef := by
    rcases le_total r (√2 * nrm x) with q | q
    · obtain ⟨u, v, a, c, ha, hc, hac, e⟩ := h
      exact ⟨u, v, a, c, ha, hc, hac, hac.trans q, e⟩
    · obtain ⟨u, v, a, c, ha, hc, hac, e⟩ := cost_trial hH x
      exact ⟨u, v, a, c, ha, hc, hac.trans q, hac, e⟩
  have k11 := (compl_blocks H).1
  have hu1 : (border H.toBlocks₁₁ (u ∘ Sum.inl) (a ^ 2)).PosSemidef := border_sub hu Sum.inl
  have hv1 : (border (1 - H.toBlocks₁₁) (v ∘ Sum.inl) (c ^ 2)).PosSemidef := by
    rw [← k11]; exact border_sub hv Sum.inl
  refine ⟨fun s => √(cut H s u (a ^ 2)) + √(cut (1 - H) (fun i => !s i) v (c ^ 2)), fun s hs => ?_,
    ?_⟩
  · have p1 := border_push hH (pdet_ne hH.layer.herm hs) hu
    have p2 : (border (schur (1 - H) fun i => !s i) (push (1 - H) (fun i => !s i) v)
        (cut (1 - H) (fun i => !s i) v (c ^ 2))).PosSemidef := by
      refine border_push hH.compl ?_ hv
      rw [k11, pdet_compl]
      exact pdet_ne hH.layer.herm hs
    refine ⟨push H s u, push H s v, _, _, Real.sqrt_nonneg _, Real.sqrt_nonneg _, le_rfl, ?_, ?_, ?_⟩
    · rw [e, push_add]
    · rwa [Real.sq_sqrt (border_nonneg p1)]
    · rw [Real.sq_sqrt (border_nonneg p2), ← schur_compl, ← push_compl]
      exact p2
  · obtain ⟨A, eA, hA⟩ := one_test hH.layer ha hu1
    obtain ⟨C, eC, hC⟩ := one_test hH.layer.compl hc hv1
    have s1 : ∑ s, mass H.toBlocks₁₁ s * √(cut H s u (a ^ 2)) = a * A := eA
    have s2 : ∑ s, mass H.toBlocks₁₁ s * √(cut (1 - H) (fun i => !s i) v (c ^ 2)) = c * C := by
      rw [← eC]
      let E : (Q → Bool) ≃ (Q → Bool) := 
        ⟨fun s i => !s i, fun s i => !s i, fun s => by ext; simp, fun s => by ext; simp⟩
      refine Fintype.sum_equiv E _ _ fun s => ?_
      have : E s = fun i => !s i := rfl
      rw [this, mass_compl, cut, k11]
    simp only [mul_add, sum_add_distrib, s1, s2]
    have l1 := abs_le_of_sq_le_sq' (border_le hH.layer.co hu1) ha
    have l2 := abs_le_of_sq_le_sq' (border_le hH.layer.compl.co hv1) hc
    have nx : nrm x ≤ nrm (u ∘ Sum.inl) + nrm (v ∘ Sum.inl) := by
      have : nrm x = nrm (x ∘ Sum.inl) := by
        rw [← sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _), nrm_sq, nrm_sq, Fintype.sum_sum_type]
        simp [hx]
      rw [this, e]
      exact nrm_add _ _
    refine (two_tests hm ha hc (nrm_nonneg _) (nrm_nonneg _) l1.2 l2.2 hA hC ?_).trans
      (mul_le_mul_of_nonneg_left hac (ρ_pos hm).le)
    exact hxr.trans (mul_le_mul_of_nonneg_left nx (Real.sqrt_nonneg _))

end Bandwidth
