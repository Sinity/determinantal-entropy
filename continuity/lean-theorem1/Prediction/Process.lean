-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction.Statement
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Topology.Order.IntermediateValue

/-! # Determinantal measures on bits

Words have determinantal probabilities. A kernel whose finite compressions are positive contractions
has exactly one determinantal process. -/
noncomputable section
namespace Prediction
open Finset MeasureTheory Matrix
open scoped ComplexOrder

section finite
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Row i of K when i is occupied, of 1 - K when it is vacant. -/
def row (K : Matrix ι ι ℂ) (i : ι) (b : Bool) : ι → ℂ :=
  if b then K i else (1 : Matrix ι ι ℂ) i - K i

def pattern (K : Matrix ι ι ℂ) (x : ι → Bool) : Matrix ι ι ℂ := of fun i => row K i (x i)

/-- The probability of the word x under the kernel K. -/
def mass (K : Matrix ι ι ℂ) (x : ι → Bool) : ℝ := (pattern K x).det.re

def sgn (b : Bool) : ℂ := if b then 1 else -1

/-- A pattern matrix is K - 1_Z with the rows of the set Z of zeros negated. -/
lemma pattern_eq (K : Matrix ι ι ℂ) (x : ι → Bool) :
    pattern K x = diagonal (fun i => sgn (x i)) * (K - diagonal fun i => if x i then 0 else 1) := by
  ext i j
  rw [diagonal_mul]
  rcases eq_or_ne i j with rfl | hij
  · cases h : x i <;> simp [pattern, row, sgn, h]
  · cases h : x i <;> simp [pattern, row, sgn, h, hij]

lemma herm_det {M : Matrix ι ι ℂ} (h : M.IsHermitian) : M.det.im = 0 := by
  have := congrArg det h.eq
  rw [det_conjTranspose] at this
  exact Complex.conj_eq_iff_im.mp this

lemma pattern_det {K : Matrix ι ι ℂ} (h : K.IsHermitian) (x : ι → Bool) :
    (pattern K x).det = (mass K x : ℂ) := by
  refine Complex.ext rfl ?_
  have a : (diagonal fun i => sgn (x i)).IsHermitian := by
    refine isHermitian_diagonal_of_self_adjoint _ ?_
    ext i; cases hi : x i <;> simp [sgn, hi]
  have b : (diagonal fun i => if x i then (0:ℂ) else 1).IsHermitian := by
    refine isHermitian_diagonal_of_self_adjoint _ ?_
    ext i; cases hi : x i <;> simp [hi]
  rw [pattern_eq, det_mul, Complex.mul_im, herm_det a, herm_det (h.sub b)]
  simp

/-- A pattern matrix of a strict contraction is invertible. -/
lemma pattern_ne {M : Matrix ι ι ℂ} (hp : M.PosDef) (hq : (1 - M).PosDef) (x : ι → Bool) :
    (pattern M x).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, e⟩ := exists_mulVec_eq_zero_iff.mpr h0
  have hM := hp.isHermitian.eq
  have prod : (M * (1 - M)).PosDef := by
    have e : M * (1 - M) = Mᴴ * (1 - M) * M + (1 - M)ᴴ * M * (1 - M) := by
      rw [hM, hq.isHermitian.eq]; noncomm_ring
    rw [e]
    exact (hq.conjTranspose_mul_mul_same hp.mulVec_injective).add
      (hp.conjTranspose_mul_mul_same hq.mulVec_injective)
  have s := prod.dotProduct_mulVec_pos hv
  have z : star v ⬝ᵥ (M * (1 - M)) *ᵥ v = 0 := by
    rw [← mulVec_mulVec, ← hM, dotProduct_mulVec, ← star_mulVec]
    refine sum_eq_zero fun i _ => ?_
    have c := congrFun e i
    have r : (pattern M x *ᵥ v) i = if x i then (M *ᵥ v) i else ((1 - M) *ᵥ v) i := by
      cases hx : x i <;> simp [pattern, mulVec, row, hx]
    rw [r] at c
    rw [Pi.star_apply, hM]
    cases hx : x i
    · rw [hx] at c
      have c : ((1 - M) *ᵥ v) i = 0 := by simpa using c
      rw [c, mul_zero]
    · rw [hx] at c
      have c : (M *ᵥ v) i = 0 := by simpa using c
      rw [c, star_zero, zero_mul]
  exact s.ne' z

/-- K and 1 - K are positive semidefinite. -/
structure Contr (K : Matrix ι ι ℂ) : Prop where
  pos : K.PosSemidef
  co : (1 - K).PosSemidef

/-- Word masses of a positive contraction are nonnegative. On the segment from 1/2 to K they do not
    vanish before the endpoint. -/
theorem Contr.mass_nonneg {K : Matrix ι ι ℂ} (h : Contr K) (x : ι → Bool) : 0 ≤ mass K x := by
  by_contra neg
  have neg : mass K x < 0 := not_le.mp neg
  let J (t : ℝ) : Matrix ι ι ℂ := ((1 - t) / 2) • 1 + t • K
  have hJ : Continuous fun t => mass (J t) x := by
    refine Complex.continuous_re.comp (Continuous.matrix_det (continuous_matrix fun i j => ?_))
    have c : Continuous fun t : ℝ => ((1 - t) / 2) • (1 : Matrix ι ι ℂ) i j + t • K i j := by
      fun_prop
    cases hx : x i
    · refine (continuous_const (y := (1 : Matrix ι ι ℂ) i j).sub c).congr fun t => ?_
      simp [pattern, row, hx, J]
    · refine c.congr fun t => ?_
      simp [pattern, row, hx, J]
  have j1 : J 1 = K := by simp [J]
  have j0 : 0 < mass (J 0) x := by
    have : pattern (J 0) x = (1/2 : ℝ) • 1 := by
      ext i j
      cases hx : x i <;> simp [pattern, row, hx, J, Matrix.one_apply]
      split_ifs <;> norm_num
    rw [mass, this, det_smul_of_tower, det_one]
    simp only [Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
    positivity
  have mem : (0:ℝ) ∈ Set.Icc (mass (J 1) x) (mass (J 0) x) := ⟨by rw [j1]; exact neg.le, j0.le⟩
  obtain ⟨t, ht, z⟩ := intermediate_value_Icc' zero_le_one hJ.continuousOn mem
  have t1 : t < 1 := ht.2.lt_of_ne fun q => by
    subst q
    simp only [j1] at z
    exact neg.ne z
  have half : 0 < (1 - t) / 2 := by linarith
  have p1 : (J t).PosDef := (PosDef.one.smul half).add_posSemidef (h.pos.smul ht.1)
  have p2 : (1 - J t).PosDef := by
    have : 1 - J t = ((1 - t) / 2) • 1 + t • (1 - K) := by simp only [J]; module
    rw [this]
    exact (PosDef.one.smul half).add_posSemidef (h.co.smul ht.1)
  refine pattern_ne p1 p2 x ?_
  rw [pattern_det p1.isHermitian, show mass (J t) x = 0 from z, Complex.ofReal_zero]

/-- Inclusion probabilities of the word law are principal minors. -/
theorem inclusion (K : Matrix ι ι ℂ) (S : Finset ι) :
    ∑ x : ι → Bool with ∀ i ∈ S, x i = true, (pattern K x).det =
      (K.submatrix (Subtype.val : S → ι) Subtype.val).det := by
  let A (i : ι) : Finset Bool := if i ∈ S then {true} else univ
  let D := (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap
  have e := D.map_sum_finset (fun i b => row K i b) A
  have f : Fintype.piFinset A = univ.filter fun x : ι → Bool => ∀ i ∈ S, x i = true := by
    ext x
    simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and, A]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ S <;> simp [h]
  rw [f] at e
  refine e.symm.trans ?_
  let M : Matrix ι ι ℂ := of fun i => if i ∈ S then K i else (1 : Matrix ι ι ℂ) i
  have g : (fun i => ∑ b ∈ A i, row K i b) = M := by
    funext i j
    by_cases h : i ∈ S
    · simp [A, M, h, row]
    · simp [A, M, h, row]
  rw [g]
  change M.det = _
  rw [twoBlockTriangular_det M (· ∈ S)]
  · have a : toBlock M (· ∈ S) (· ∈ S) = K.submatrix (Subtype.val : S → ι) Subtype.val := by
      ext i j
      simp [M, toBlock, i.2]
    have b : toBlock M (fun i => ¬i ∈ S) (fun i => ¬i ∈ S) = 1 := by
      ext i j
      simp [M, toBlock, i.2, Matrix.one_apply, Subtype.ext_iff]
    rw [a, b, det_one, mul_one]
    convert rfl
  · intro i hi j hj
    have : i ≠ j := fun h => hi (h ▸ hj)
    simp [M, hi, this]

theorem inclusion_mass (K : Matrix ι ι ℂ) (S : Finset ι) :
    ∑ x : ι → Bool with ∀ i ∈ S, x i = true, mass K x =
      (K.submatrix (Subtype.val : S → ι) Subtype.val).det.re := by
  rw [← inclusion, Complex.re_sum]; rfl

lemma mass_sum (K : Matrix ι ι ℂ) : ∑ x, mass K x = 1 := by
  simpa using inclusion_mass K ∅

/-- Inclusion sums determine a function on words. -/
theorem word_ext {p r : (ι → Bool) → ℝ}
    (h : ∀ S : Finset ι, ∑ x : ι → Bool with ∀ i ∈ S, x i = true, p x =
      ∑ x : ι → Bool with ∀ i ∈ S, x i = true, r x) : p = r := by
  let N (x : ι → Bool) : ℕ := #{i | x i = false}
  suffices ∀ n, ∀ x, N x = n → p x = r x from funext fun x => this _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    let S : Finset ι := {i | x i = true}
    have hm : x ∈ ({y | ∀ i ∈ S, y i = true} : Finset (ι → Bool)) := by simp [S]
    have := h S
    rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm] at this
    have e : ∑ y ∈ ({y | ∀ i ∈ S, y i = true} : Finset (ι → Bool)).erase x, p y =
        ∑ y ∈ ({y | ∀ i ∈ S, y i = true} : Finset (ι → Bool)).erase x, r y := by
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hne, hy⟩ := mem_erase.mp hy
      have hy : ∀ i, x i = true → y i = true := by simpa [S] using hy
      refine ih (N y) ?_ y rfl
      rw [← hx]
      refine card_lt_card ⟨fun i hi => ?_, fun hs => hne ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hi ⊢
        by_contra hc
        rw [hy i (by simpa using hc)] at hi
        exact Bool.noConfusion hi
      · funext i
        cases hxi : x i
        · have := hs (show i ∈ ({i | x i = false} : Finset ι) by simp [hxi])
          simpa using this
        · exact hy i hxi
    linarith

/-- Marginals of the word law. -/
theorem marginal {κ : Type} [Fintype κ] [DecidableEq κ] {e : κ → ι} (he : Function.Injective e)
    (K : Matrix ι ι ℂ) (x : κ → Bool) :
    ∑ y : ι → Bool with (fun i => y (e i)) = x, mass K y = mass (K.submatrix e e) x := by
  revert x
  rw [← funext_iff]
  refine word_ext fun S => ?_
  rw [inclusion_mass]
  have a : ∑ x : κ → Bool with ∀ i ∈ S, x i = true,
      ∑ y : ι → Bool with (fun i => y (e i)) = x, mass K y =
      ∑ y : ι → Bool with ∀ i ∈ S.map ⟨e, he⟩, y i = true, mass K y := by
    rw [← sum_fiberwise_of_maps_to (s := {y : ι → Bool | ∀ i ∈ S.map ⟨e, he⟩, y i = true})
      (t := {x : κ → Bool | ∀ i ∈ S, x i = true}) (g := fun y i => y (e i))]
    · refine sum_congr rfl fun x hx => sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      constructor
      · rintro rfl
        exact ⟨by simpa using hx, rfl⟩
      · exact fun h => h.2
    · intro y hy
      simpa using hy
  rw [a, inclusion_mass]
  let E : S ≃ (S.map ⟨e, he⟩ : Finset ι) := S.equivMap ⟨e, he⟩
  rw [← det_submatrix_equiv_self E]
  rfl

end finite

variable {V : Type} [DecidableEq V]

/-- Law of the word on a finite set. -/
def word (μ : Measure (V → Bool)) (F : Finset V) (x : F → Bool) : ℝ :=
  μ.real {ω | ∀ i : F, ω i.1 = x i}

omit [DecidableEq V] in
lemma meas_site (i : V) (b : Bool) : MeasurableSet {ω : V → Bool | ω i = b} :=
  show MeasurableSet ((fun ω : V → Bool => ω i) ⁻¹' {b}) from
    measurable_pi_apply i (measurableSet_singleton b)

omit [DecidableEq V] in
lemma word_meas (F : Finset V) (x : F → Bool) :
    MeasurableSet {ω : V → Bool | ∀ i : F, ω i.1 = x i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => meas_site i.1 (x i)

/-- The inclusion probabilities determine all word probabilities. -/
theorem IsDPP.word_eq {μ : Measure (V → Bool)} {K : V → V → ℂ} (h : IsDPP μ K) (F : Finset V) :
    word μ F = mass (of fun i j : F => K i.1 j.1) := by
  have := h.prob
  refine word_ext fun S => ?_
  rw [inclusion_mass]
  have a : ∑ x : F → Bool with ∀ i ∈ S, x i = true, word μ F x =
      μ.real {ω | ∀ i ∈ S.map (Function.Embedding.subtype _), ω i = true} := by
    unfold word
    rw [← measureReal_biUnion_finset]
    · congr 1
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, e⟩ i hi
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
        exact (e j).trans (hx j hj)
      · exact fun h => ⟨fun i => ω i.1, fun i hi => h _ (mem_map_of_mem _ hi), fun i => rfl⟩
    · intro x _ y _ hxy
      refine Set.disjoint_left.mpr fun ω h1 h2 => hxy (funext fun i => ?_)
      exact (h1 i).symm.trans (h2 i)
    · exact fun x _ => word_meas F x
  have b := congrArg Complex.re (h.minors (S.map (Function.Embedding.subtype _)))
  rw [Complex.ofReal_re] at b
  rw [a, b]
  let E := S.equivMap (Function.Embedding.subtype (· ∈ F))
  rw [← det_submatrix_equiv_self E]
  rfl

/-- Finite marginal as a measure. -/
def finLaw (K : V → V → ℂ) (F : Finset V) : Measure (F → Bool) :=
  ∑ x, ENNReal.ofReal (mass (of fun i j : F => K i.1 j.1) x) • Measure.dirac x

/-- A kernel all of whose finite compressions are positive contractions has exactly one
    determinantal process. -/
theorem exists_dpp (K : V → V → ℂ) (h : ∀ F : Finset V, Contr (of fun i j : F => K i.1 j.1)) :
    ∃! μ : Measure (V → Bool), IsDPP μ K := by
  have ap (F : Finset V) (s : Set (F → Bool)) : finLaw K F s =
      ∑ x, ENNReal.ofReal (mass (of fun i j : F => K i.1 j.1) x) * s.indicator 1 x := by
    simp [finLaw, Measure.dirac_apply' _ (Set.toFinite s).measurableSet]
  have pr (F : Finset V) : IsProbabilityMeasure (finLaw K F) := by
    refine ⟨?_⟩
    rw [ap]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => (h F).mass_nonneg x, mass_sum,
      ENNReal.ofReal_one]
  have sing (F : Finset V) (x : F → Bool) :
      finLaw K F {x} = ENNReal.ofReal (mass (of fun i j : F => K i.1 j.1) x) := by
    rw [ap, sum_eq_single x] <;> simp +contextual [Set.indicator]
  have proj : IsProjectiveMeasureFamily (α := fun _ : V => Bool) (finLaw K) := by
    intro I J hJ
    refine Measure.ext_of_singleton fun x => ?_
    rw [Measure.map_apply (Finset.measurable_restrict₂ (X := fun _ : V => Bool) hJ)
      (measurableSet_singleton x), sing, ap]
    have inj : Function.Injective fun i : J => (⟨i.1, hJ i.2⟩ : I) :=
      fun a b e => Subtype.ext (congrArg (fun z : I => z.1) e)
    have := marginal inj (of fun i j : I => K i.1 j.1) x
    change _ = mass (of fun i j : J => K i.1 j.1) x at this
    rw [← this, ENNReal.ofReal_sum_of_nonneg fun y _ => (h I).mass_nonneg y, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases e : (fun i : J => y ⟨i.1, hJ i.2⟩) = x
    · have : y ∈ restrict₂ (π := fun _ => Bool) hJ ⁻¹' {x} := e
      rw [ite_eq_left e, Set.indicator_of_mem this]; simp
    · have : y ∉ restrict₂ (π := fun _ => Bool) hJ ⁻¹' {x} := e
      rw [ite_eq_right e, Set.indicator_of_notMem this]; simp
  have lim := isProjectiveLimit_projectiveLimit proj
  have wordSet (F : Finset V) (x : F → Bool) :
      {ω : V → Bool | ∀ i : F, ω i.1 = x i} = F.restrict (π := fun _ => Bool) ⁻¹' {x} := by
    ext ω; simp [funext_iff]
  refine ⟨projectiveLimit _ proj, ⟨lim.isProbabilityMeasure, fun S => ?_⟩, fun ν hν => ?_⟩
  · have e : {ω : V → Bool | ∀ i ∈ S, ω i = true} =
        S.restrict (π := fun _ => Bool) ⁻¹' {fun _ => true} := by
      ext ω; simp [funext_iff]
    have := lim S
    have m : (projectiveLimit _ proj) (S.restrict (π := fun _ => Bool) ⁻¹' {fun _ => true}) =
        finLaw K S {fun _ => true} := by
      rw [← this, Measure.map_apply (Finset.measurable_restrict (X := fun _ : V => Bool) S)
        (measurableSet_singleton _)]
    rw [e, Measure.real, m, sing, ENNReal.toReal_ofReal ((h S).mass_nonneg _),
      ← pattern_det (h S).pos.isHermitian]
    congr 1
  · have := hν.prob
    refine IsProjectiveLimit.unique (P := finLaw K) (fun F => ?_) lim
    refine Measure.ext_of_singleton fun x => ?_
    rw [Measure.map_apply (Finset.measurable_restrict (X := fun _ : V => Bool) F)
      (measurableSet_singleton x), sing, ← wordSet, ← hν.word_eq F, word, ofReal_measureReal]

end Prediction
