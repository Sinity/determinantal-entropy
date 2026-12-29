-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction.Process

/-! Cylinder probabilities of a determinantal process. After any word of positive probability the
    occupied sites are again determinantal, with a Hermitian Schur complement as kernel. Two sites
    are therefore negatively correlated given any word. -/
noncomputable section
namespace Prediction
open MeasureTheory Finset
open Matrix hiding row
open scoped ComplexOrder ComplexConjugate

variable {V : Type} [DecidableEq V]

/-- Configurations that agree with x on F. -/
def cyl (F : Finset V) (x : V → Bool) : Set (V → Bool) := {ω | ∀ i ∈ F, ω i = x i}

omit [DecidableEq V] in
lemma meas_cyl (F : Finset V) (x : V → Bool) : MeasurableSet (cyl F x) := by
  have : cyl F x = ⋂ i ∈ F, {ω : V → Bool | ω i = x i} := by ext; simp [cyl]
  rw [this]
  exact Finset.measurableSet_biInter F fun i _ => meas_site i (x i)

omit [DecidableEq V] in
lemma cyl_congr {F : Finset V} {x y : V → Bool} (h : ∀ i ∈ F, x i = y i) : cyl F x = cyl F y := by
  ext ω
  exact forall₂_congr fun i hi => by rw [h i hi]

lemma cyl_insert (F : Finset V) (i : V) (x : V → Bool) :
    cyl (insert i F) x = cyl F x ∩ {ω | ω i = x i} := by
  ext ω
  simp only [cyl, mem_insert, forall_eq_or_imp, Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact and_comm

lemma cyl_union (F E : Finset V) (x : V → Bool) : cyl (F ∪ E) x = cyl F x ∩ cyl E x := by
  ext ω
  simp only [cyl, mem_union, or_imp, forall_and, Set.mem_ofPred_eq, Set.mem_inter_iff]

section dpp
variable {μ : Measure (V → Bool)} {K : V → V → ℂ}

/-- Word probabilities along an injective family of sites. -/
theorem family (h : IsDPP μ K) {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → V}
    (he : Function.Injective e) (w : ι → Bool) :
    μ.real {ω | ∀ a, ω (e a) = w a} = mass (of fun a b => K (e a) (e b)) w := by
  let F : Finset V := univ.map ⟨e, he⟩
  let E : ι ≃ F := (Equiv.ofInjective e he).trans (Equiv.subtypeEquivRight fun v => by simp [F])
  have eE (a : ι) : (E a : V) = e a := rfl
  have a := congrFun (h.word_eq F) fun i => w (E.symm i)
  have b : {ω : V → Bool | ∀ i : F, ω i.1 = w (E.symm i)} = {ω | ∀ a, ω (e a) = w a} := by
    ext ω
    constructor
    · intro q a
      simpa [eE] using q (E a)
    · intro q i
      have := q (E.symm i)
      rwa [← eE, E.apply_symm_apply] at this
  rw [word, b] at a
  rw [a, mass, mass]
  congr 1
  rw [← det_submatrix_equiv_self E]
  congr 1
  ext a b
  simp only [pattern, row, submatrix_apply, of_apply, E.symm_apply_apply]
  cases w a
  · simp [Matrix.one_apply, eE]
  · simp [eE]

/-- The Hermitian matrix K - 1_Z on a finite family, where Z is the set of zeros of the word. -/
def core (K : V → V → ℂ) {ι : Type} [DecidableEq ι] (e : ι → V) (w : ι → Bool) : Matrix ι ι ℂ :=
  of (fun a b => K (e a) (e b)) - diagonal fun a => if w a then 0 else 1

/-- Kernel of the occupied sites after the word w on the family e. -/
def after (K : V → V → ℂ) {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → V) (w : ι → Bool)
    (u v : V) : ℂ :=
  K u v - ∑ a, ∑ b, K u (e a) * (core K e w)⁻¹ a b * K (e b) v

variable (hK : ∀ u v, conj (K v u) = K u v)
include hK

omit [DecidableEq V] in
lemma core_herm {ι : Type} [DecidableEq ι] (e : ι → V) (w : ι → Bool) :
    (core K e w).IsHermitian := by
  ext a b
  rcases eq_or_ne a b with rfl | hab
  · cases h : w a <;> simp [core, h, hK]
  · simp [core, hab, hab.symm, hK]

omit [DecidableEq V] in
lemma after_herm {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → V) (w : ι → Bool) (u v : V) :
    conj (after K e w v u) = after K e w u v := by
  have q := (core_herm hK e w).inv
  have r (a b) : conj ((core K e w)⁻¹ a b) = (core K e w)⁻¹ b a := q.apply b a
  simp only [after, map_sub, map_sum, map_mul, hK, r]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

omit hK [DecidableEq V] in
/-- Splitting the determinant at a word with nonzero determinant. -/
theorem split {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι → V) (u : κ → V) (w : ι → Bool)
    (h0 : (pattern (of fun a b => K (e a) (e b)) w).det ≠ 0) :
    (pattern (of fun a b : ι ⊕ κ => K (Sum.elim e u a) (Sum.elim e u b))
      (Sum.elim w fun _ => true)).det =
    (pattern (of fun a b => K (e a) (e b)) w).det * (of fun a b => after K e w (u a) (u b)).det := by
  set A := pattern (of fun a b => K (e a) (e b)) w
  let D : Matrix ι ι ℂ := diagonal fun a => sgn (w a)
  have DD : D * D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext a; cases w a <;> simp [sgn]
  have hA : A = D * core K e w := pattern_eq _ _
  have hc : IsUnit (core K e w).det := by
    refine isUnit_iff_ne_zero.mpr fun q => h0 ?_
    rw [hA, det_mul, q, mul_zero]
  have inv : A⁻¹ * D = (core K e w)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [Matrix.mul_assoc, ← hA]
    exact Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h0)
  let B : Matrix ι κ ℂ := of fun a b => K (e a) (u b)
  let C : Matrix κ ι ℂ := of fun a b => K (u a) (e b)
  have blocks : pattern (of fun a b : ι ⊕ κ => K (Sum.elim e u a) (Sum.elim e u b))
      (Sum.elim w fun _ => true) = fromBlocks A (D * B) C (of fun a b => K (u a) (u b)) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · cases h : w a <;> simp [A, pattern, row, h, Matrix.one_apply]
    · rw [fromBlocks_apply₁₂, diagonal_mul]
      cases h : w a <;> simp [pattern, row, h, B, sgn]
    · simp [pattern, row, C]
    · simp [pattern, row]
  have := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr h0)
  rw [blocks, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  congr 2
  ext a b
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹, inv, ← Matrix.mul_assoc, Matrix.sub_apply,
    Matrix.mul_apply]
  simp only [of_apply, after, Matrix.mul_apply, sum_mul, B, C]
  rw [sum_comm]

omit [DecidableEq V] in
lemma mass_det {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι → V) (w : ι → Bool) :
    (mass (of fun a b => K (e a) (e b)) w : ℂ) =
      (pattern (of fun a b => K (e a) (e b)) w).det := by
  have : (of fun a b => K (e a) (e b)).IsHermitian := by ext a b; exact hK _ _
  exact (pattern_det this w).symm

/-- After the word x on F, further sites are occupied with determinantal probabilities. -/
theorem ones_after (h : IsDPP μ K) (F : Finset V) (x : V → Bool) {κ : Type} [Fintype κ]
    [DecidableEq κ] {u : κ → V} (hu : Function.Injective u) (hF : ∀ a, u a ∉ F)
    (h0 : μ.real (cyl F x) ≠ 0) :
    (μ.real (cyl F x ∩ {ω | ∀ a, ω (u a) = true}) : ℂ) = μ.real (cyl F x) *
      (of fun a b => after K (Subtype.val : F → V) (fun i => x i) (u a) (u b)).det := by
  have e1 : cyl F x = {ω | ∀ a : F, ω a.1 = x a} := by ext ω; simp [cyl]
  have e2 : cyl F x ∩ {ω | ∀ a, ω (u a) = true} = {ω | ∀ a : F ⊕ κ,
      ω (Sum.elim Subtype.val u a) = Sum.elim (fun i : F => x i) (fun _ => true) a} := by
    ext ω; simp [cyl]
  have p1 := family h (Subtype.val_injective (p := (· ∈ F))) fun i => x i
  have p2 := family h (Subtype.val_injective.sumElim hu fun a b q => hF b (q ▸ a.2))
    (Sum.elim (fun i : F => x i) fun _ => true)
  rw [← e1] at p1
  rw [← e2] at p2
  rw [p2, mass_det hK, split, ← mass_det hK, ← p1]
  rw [← mass_det hK, ← p1]
  exact_mod_cast h0

/-- Two sites are negatively correlated after every word. -/
theorem pair (h : IsDPP μ K) (F : Finset V) (x : V → Bool) {i j : V} (hij : i ≠ j) (hi : i ∉ F)
    (hj : j ∉ F) :
    μ.real (cyl F x ∩ {ω | ω i = true} ∩ {ω | ω j = true}) * μ.real (cyl F x) ≤
      μ.real (cyl F x ∩ {ω | ω i = true}) * μ.real (cyl F x ∩ {ω | ω j = true}) := by
  rcases eq_or_ne (μ.real (cyl F x)) 0 with h0 | h0
  · rw [h0, mul_zero]; positivity
  set k := after K (Subtype.val : F → V) fun i => x i
  have sing (v : V) (hv : v ∉ F) :
      (μ.real (cyl F x ∩ {ω | ω v = true}) : ℂ) = μ.real (cyl F x) * k v v := by
    have := ones_after hK h F x (u := fun _ : Unit => v) (fun _ _ _ => rfl) (fun _ => hv) h0
    simpa using this
  have two : (μ.real (cyl F x ∩ {ω | ω i = true} ∩ {ω | ω j = true}) : ℂ) =
      μ.real (cyl F x) * (k i i * k j j - k i j * k j i) := by
    have inj : Function.Injective ![i, j] := by
      intro a b q
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd q hij
      · exact absurd q hij.symm
      · rfl
    have := ones_after hK h F x inj (by intro a; fin_cases a <;> assumption) h0
    have e : cyl F x ∩ {ω | ω i = true} ∩ {ω | ω j = true} =
        cyl F x ∩ {ω | ∀ a, ω (![i, j] a) = true} := by
      rw [Set.inter_assoc]
      congr 1
      ext ω
      simp [Fin.forall_fin_two]
    rw [e, this, det_fin_two]
    rfl
  have kk : k i j * k j i = (‖k i j‖ ^ 2 : ℝ) := by
    have c : conj (k i j) = k j i := after_herm hK _ _ j i
    rw [← c]
    exact_mod_cast Complex.mul_conj' (k i j)
  have key : ((μ.real (cyl F x ∩ {ω | ω i = true} ∩ {ω | ω j = true}) * μ.real (cyl F x) : ℝ) : ℂ) =
      ((μ.real (cyl F x ∩ {ω | ω i = true}) * μ.real (cyl F x ∩ {ω | ω j = true}) -
        (μ.real (cyl F x) * ‖k i j‖) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, two, kk, Complex.ofReal_sub, Complex.ofReal_mul, sing i hi, sing j hj]
    push_cast; ring
  rw [Complex.ofReal_injective key]
  exact sub_le_self _ (sq_nonneg _)

end dpp

/-- A determinantal process whose finite kernels K and 1 - K are positive definite. -/
structure Strict (μ : Measure (V → Bool)) (K : V → V → ℂ) : Prop where
  dpp : IsDPP μ K
  herm : ∀ u v, conj (K v u) = K u v
  pos : ∀ F : Finset V, (of fun i j : F => K i.1 j.1).PosDef
  co : ∀ F : Finset V, (1 - of fun i j : F => K i.1 j.1).PosDef

/-- Every finite word has positive probability. -/
theorem Strict.word_pos {μ : Measure (V → Bool)} {K : V → V → ℂ} (h : Strict μ K) (F : Finset V)
    (x : V → Bool) : 0 < μ.real (cyl F x) := by
  refine measureReal_nonneg.lt_of_ne' fun q => ?_
  have e1 : cyl F x = {ω | ∀ a : F, ω a.1 = x a} := by ext ω; simp [cyl]
  have p := family h.dpp (Subtype.val_injective (p := (· ∈ F))) fun i => x i
  rw [← e1, q] at p
  refine pattern_ne (h.pos F) (h.co F) (fun i => x i) ?_
  rw [← mass_det h.herm, ← p, Complex.ofReal_zero]

end Prediction
