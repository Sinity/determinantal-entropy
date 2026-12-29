-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Bandwidth.Schur

/-! # Averages over what is observed

`Obs g K f o` is the sum of g(P(X_o = 1, w), P(X_o = 0, w)) over all words w at the sites f. For the
entropy function g it is a conditional entropy, for g(x,y) = xy/(x+y) the expected variance of the
prediction. The chain rule reads a layer first and continues with the conditional kernel. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Bandwidth
open Finset Matrix
open scoped ComplexOrder

variable {ι κ V Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
variable {𝕜 : Type*} [RCLike 𝕜]

lemma pdet_ne {K : Matrix ι ι 𝕜} (h : K.IsHermitian) {x : ι → Bool} (h0 : mass K x ≠ 0) :
    pdet K x ≠ 0 := by
  rw [← mass_det h]; exact_mod_cast h0

lemma Contr.herm {K : Matrix ι ι 𝕜} (h : Contr K) : K.IsHermitian := h.pos.isHermitian

lemma mass_marginal {e : κ → ι} (he : Function.Injective e) (K : Matrix ι ι 𝕜) (x : κ → Bool) :
    ∑ y : ι → Bool with (fun i => y (e i)) = x, mass K y = mass (K.submatrix e e) x := by
  have := congrArg (RCLike.re : 𝕜 → ℝ) (marginal he K x)
  simpa [mass] using this

lemma mass_marginal_inl (K : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜) (x : ι → Bool) :
    ∑ y : κ → Bool, mass K (Sum.elim x y) = mass K.toBlocks₁₁ x := by
  have := congrArg (RCLike.re : 𝕜 → ℝ) (marginal_inl K x)
  simpa [mass] using this

lemma mass_equiv (e : κ ≃ ι) (K : Matrix ι ι 𝕜) (x : ι → Bool) :
    mass (K.submatrix e e) (x ∘ e) = mass K x := by rw [mass, pdet_equiv, mass]

lemma mass_compl (K : Matrix ι ι 𝕜) (x : ι → Bool) :
    mass (1 - K) (fun i => !x i) = mass K x := by rw [mass, pdet_compl, mass]

lemma Contr.mass_zero {K : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜} (h : Contr K) {s : ι → Bool}
    (h0 : mass K.toBlocks₁₁ s = 0) (w : κ → Bool) : mass K (Sum.elim s w) = 0 := by
  rw [← mass_marginal_inl] at h0
  exact (sum_eq_zero_iff_of_nonneg fun y _ => h.mass_nonneg _).mp h0 w (mem_univ w)

/-- The chain rule for probabilities. -/
lemma Contr.mass_chain {K : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜} (h : Contr K) (s : ι → Bool)
    (w : κ → Bool) :
    mass K (Sum.elim s w) = mass K.toBlocks₁₁ s * mass (Bandwidth.schur K s) w := by
  by_cases h0 : mass K.toBlocks₁₁ s = 0
  · rw [h.mass_zero h0, h0, zero_mul]
  · have p := pdet_ne h.layer.herm h0
    rw [mass, chain K p, ← mass_det h.layer.herm, RCLike.re_ofReal_mul, ← mass]

/-- The sites f together with o. -/
def site (f : ι → V) (o : V) : ι ⊕ Unit → V := Sum.elim f fun _ => o

def Obs (g : ℝ → ℝ → ℝ) (K : Matrix V V 𝕜) (f : ι → V) (o : V) : ℝ :=
  ∑ w : ι → Bool, g (mass (K.submatrix (site f o) (site f o)) (Sum.elim w fun _ => true))
    (mass (K.submatrix (site f o) (site f o)) (Sum.elim w fun _ => false))

def Hom (g : ℝ → ℝ → ℝ) : Prop := ∀ c x y : ℝ, 0 ≤ c → g (c * x) (c * y) = c * g x y

/-- Homogeneous and superadditive, like the perspective of a concave function. -/
structure Persp (g : ℝ → ℝ → ℝ) : Prop where
  hom : Hom g
  add : ∀ x y x' y' : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ x' → 0 ≤ y' → g x y + g x' y' ≤ g (x + x') (y + y')

lemma Persp.zero {g : ℝ → ℝ → ℝ} (h : Persp g) : g 0 0 = 0 := by
  simpa using h.hom 0 0 0 le_rfl

lemma Persp.sum {g : ℝ → ℝ → ℝ} (h : Persp g) {α : Type*} (s : Finset α) (x y : α → ℝ)
    (hx : ∀ a ∈ s, 0 ≤ x a) (hy : ∀ a ∈ s, 0 ≤ y a) :
    ∑ a ∈ s, g (x a) (y a) ≤ g (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, sum_insert ha]
    have hx' : ∀ b ∈ s, 0 ≤ x b := fun b hb => hx b (mem_insert_of_mem hb)
    have hy' : ∀ b ∈ s, 0 ≤ y b := fun b hb => hy b (mem_insert_of_mem hb)
    exact (add_le_add_right (ih hx' hy') _).trans (h.add _ _ _ _ (hx a (mem_insert_self a s))
      (hy a (mem_insert_self a s)) (sum_nonneg hx') (sum_nonneg hy'))

variable (g : ℝ → ℝ → ℝ)

lemma obs_sub (K : Matrix V V 𝕜) {W : Type*} [Fintype W] [DecidableEq W] (h : W → V) (f : ι → W)
    (o : W) : Obs g (K.submatrix h h) f o = Obs g K (h ∘ f) (h o) := by
  have : h ∘ site f o = site (h ∘ f) (h o) := by ext (i | i) <;> rfl
  simp only [Obs, submatrix_submatrix, this]

lemma obs_equiv (K : Matrix V V 𝕜) (e : κ ≃ ι) (f : ι → V) (o : V) :
    Obs g K (f ∘ e) o = Obs g K f o := by
  let E : κ ⊕ Unit ≃ ι ⊕ Unit := e.sumCongr (Equiv.refl _)
  have a : site (f ∘ e) o = site f o ∘ E := by ext (i | i) <;> rfl
  have b (w : ι → Bool) (z : Bool) : Sum.elim (w ∘ e) (fun _ : Unit => z) =
      Sum.elim w (fun _ => z) ∘ E := by ext (i | i) <;> rfl
  unfold Obs
  rw [← (e.symm.arrowCongr (Equiv.refl Bool)).sum_comp]
  refine sum_congr rfl fun w _ => ?_
  have c : (e.symm.arrowCongr (Equiv.refl Bool)) w = w ∘ e := by ext i; simp [Equiv.arrowCongr]
  rw [c, a, b, b, ← submatrix_submatrix, mass_equiv, mass_equiv]

variable {g}

/-- Reading the layer Q first. -/
theorem obs_chain (hg : Hom g) {K : Matrix (Q ⊕ V) (Q ⊕ V) 𝕜} (hK : Contr K) {f : ι → V} {o : V}
    (hf : Function.Injective (site f o)) :
    Obs g K (Sum.map id f) (Sum.inr o) =
      ∑ s : Q → Bool, mass K.toBlocks₁₁ s * Obs g (schur K s) f o := by
  let E : (Q ⊕ ι) ⊕ Unit ≃ Q ⊕ (ι ⊕ Unit) := Equiv.sumAssoc _ _ _
  let K' : Matrix (Q ⊕ (ι ⊕ Unit)) (Q ⊕ (ι ⊕ Unit)) 𝕜 :=
    K.submatrix (Sum.map id (site f o)) (Sum.map id (site f o))
  have hK' : Contr K' := hK.sub (Function.injective_id.sumMap hf)
  have a : K.submatrix (site (Sum.map id f) (Sum.inr o)) (site (Sum.map id f) (Sum.inr o)) =
      K'.submatrix E E := by
    rw [submatrix_submatrix]
    have : site (Sum.map id f) (Sum.inr o) = Sum.map id (site f o) ∘ E := by
      ext ((i | i) | i) <;> rfl
    rw [this]
  have b (s : Q → Bool) (w : ι → Bool) (z : Bool) :
      Sum.elim (Sum.elim s w) (fun _ : Unit => z) =
        Sum.elim s (Sum.elim w fun _ : Unit => z) ∘ E := by ext ((i | i) | i) <;> rfl
  have c (s : Q → Bool) : schur K' s = (schur K s).submatrix (site f o) (site f o) := rfl
  have d : K'.toBlocks₁₁ = K.toBlocks₁₁ := rfl
  unfold Obs
  rw [← (Equiv.sumArrowEquivProdArrow Q ι Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have e : (Equiv.sumArrowEquivProdArrow Q ι Bool).symm (s, w) = Sum.elim s w := rfl
  rw [e, a, b, b, mass_equiv, mass_equiv, hK'.mass_chain, hK'.mass_chain, c, d,
    hg _ _ _ (hK.layer.mass_nonneg s)]

/-- Observing more sites lowers the average. -/
theorem obs_mono (hg : Persp g) {K : Matrix V V 𝕜} (hK : Contr K) {f : ι → V} {f' : κ → V} {o : V}
    (hf : Function.Injective (site (Sum.elim f f') o)) :
    Obs g K (Sum.elim f f') o ≤ Obs g K f o := by
  let E : (ι ⊕ Unit) ⊕ κ → (ι ⊕ κ) ⊕ Unit :=
    Sum.elim (Sum.map Sum.inl id) (Sum.inl ∘ Sum.inr)
  have hE : Function.Bijective E := by
    constructor
    · rintro ((i | i) | i) ((j | j) | j) h <;> simp_all [E]
    · rintro ((i | i) | i)
      · exact ⟨Sum.inl (Sum.inl i), rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
      · exact ⟨Sum.inl (Sum.inr i), rfl⟩
  let E := Equiv.ofBijective E hE
  let M := K.submatrix (site (Sum.elim f f') o) (site (Sum.elim f f') o)
  have hM : Contr M := hK.sub hf
  have a : (M.submatrix E E).toBlocks₁₁ = K.submatrix (site f o) (site f o) := by
    ext (i | i) (j | j) <;> rfl
  have b (w : ι → Bool) (v : κ → Bool) (z : Bool) :
      Sum.elim (Sum.elim w fun _ : Unit => z) v = Sum.elim (Sum.elim w v) (fun _ : Unit => z) ∘ E := by
    ext ((i | i) | i) <;> rfl
  have c (w : ι → Bool) (z : Bool) :
      mass (K.submatrix (site f o) (site f o)) (Sum.elim w fun _ => z) =
        ∑ v : κ → Bool, mass M (Sum.elim (Sum.elim w v) fun _ => z) := by
    rw [← a, ← mass_marginal_inl]
    refine sum_congr rfl fun v _ => ?_
    rw [b, mass_equiv]
  unfold Obs
  rw [← (Equiv.sumArrowEquivProdArrow ι κ Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_le_sum fun w _ => ?_
  rw [c, c]
  exact hg.sum univ _ _ (fun v _ => hM.mass_nonneg _) fun v _ => hM.mass_nonneg _

lemma mass_unit (M : Matrix Unit Unit 𝕜) (z : Bool) :
    mass M (fun _ => z) = if z then RCLike.re (M () ()) else 1 - RCLike.re (M () ()) := by
  rw [mass, pdet, det_unique]
  cases z <;> simp [pattern, row]

/-- Nothing observed. -/
lemma obs_empty [IsEmpty ι] (K : Matrix V V 𝕜) (f : ι → V) (o : V) :
    Obs g K f o = g (RCLike.re (K o o)) (1 - RCLike.re (K o o)) := by
  let E : Unit ≃ ι ⊕ Unit := (Equiv.emptySum ι Unit).symm
  unfold Obs
  rw [Fintype.sum_unique]
  have a (w : ι → Bool) (z : Bool) : mass (K.submatrix (site f o) (site f o))
      (Sum.elim w fun _ => z) = if z then RCLike.re (K o o) else
        1 - RCLike.re (K o o) := by
    rw [← mass_equiv E]
    exact mass_unit _ z
  simp only [a, ite_true, Bool.false_eq_true, ite_false]

end Bandwidth
