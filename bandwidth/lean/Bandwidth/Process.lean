-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Bandwidth.Statement
import Bandwidth.Entropy
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # From the process to determinants

Every kernel between 0 and 1 has exactly one process, conditional entropies are averages `Obs`, and
the loss at a site is a difference of two such averages over the sites counted backwards from it.
The first two results adapt `Past/Process.lean` (commit 4694fc02) to `Fin n`. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Bandwidth
open Finset Matrix MeasureTheory Real
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {μ : Measure (Fin n → Bool)} {K : Matrix (Fin n) (Fin n) ℂ}

lemma mass_inclusion (K : Matrix ι ι ℂ) (S : Finset ι) :
    ∑ x : ι → Bool with ∀ i ∈ S, x i = true, mass K x =
      (K.submatrix (Subtype.val : S → ι) Subtype.val).det.re := by
  rw [← inclusion, Complex.re_sum]; rfl

/-- Word probabilities along an injective family of sites. -/
theorem IsDPP.word (h : IsDPP μ K) {e : ι → Fin n} (he : Function.Injective e) (w : ι → Bool) :
    μ.real {x | ∀ a, x (e a) = w a} = mass (K.submatrix e e) w := by
  have := h.prob
  revert w
  rw [← funext_iff]
  refine word_ext fun S => ?_
  rw [mass_inclusion]
  have a : ∑ w : ι → Bool with ∀ i ∈ S, w i = true, μ.real {x | ∀ a, x (e a) = w a} =
      μ.real {x | ∀ i ∈ S.map ⟨e, he⟩, x i = true} := by
    rw [← measureReal_biUnion_finset]
    · congr 1
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, q⟩ i hi
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
        exact (q j).trans (hw j hj)
      · exact fun q => ⟨fun i => x (e i), fun i hi => q _ (mem_map_of_mem _ hi), fun i => rfl⟩
    · intro w _ v _ hwv
      refine Set.disjoint_left.mpr fun x h1 h2 => hwv (funext fun i => ?_)
      exact (h1 i).symm.trans (h2 i)
    · exact fun w _ => (Set.toFinite _).measurableSet
  have b := congrArg Complex.re (h.minors (S.map ⟨e, he⟩))
  rw [Complex.ofReal_re] at b
  rw [a, b]
  let E := S.equivMap ⟨e, he⟩
  rw [← det_submatrix_equiv_self E]
  rfl

/-- A positive contraction has exactly one determinantal process. -/
theorem existsUnique_dpp (h : Contr K) : ∃! μ : Measure (Fin n → Bool), IsDPP μ K := by
  let ν : Measure (Fin n → Bool) := ∑ x, ENNReal.ofReal (mass K x) • Measure.dirac x
  have ap (s : Set (Fin n → Bool)) :
      ν s = ∑ x, ENNReal.ofReal (mass K x) * s.indicator 1 x := by
    simp [ν, Measure.dirac_apply' _ (Set.toFinite s).measurableSet]
  have pr : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [ap]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => h.mass_nonneg x, mass_sum, ENNReal.ofReal_one]
  have sing (x : Fin n → Bool) : ν {x} = ENNReal.ofReal (mass K x) := by
    rw [ap, sum_eq_single x] <;> simp +contextual [Set.indicator]
  have one (μ : Measure (Fin n → Bool)) (hμ : IsDPP μ K) (x : Fin n → Bool) :
      μ.real {x} = mass K x := by
    have := hμ.word (e := id) Function.injective_id x
    rw [submatrix_id_id] at this
    rw [← this]
    congr 1; ext y; simp [funext_iff]
  refine ⟨ν, ⟨pr, fun S => ?_⟩, fun μ hμ => ?_⟩
  · have herm := (h.sub (Subtype.val_injective (p := (· ∈ S)))).herm
    have q : ν.real {x | ∀ i ∈ S, x i = true} =
        (K.submatrix (Subtype.val : S → Fin n) Subtype.val).det.re := by
      rw [← mass_inclusion, Measure.real, ap, ENNReal.toReal_sum fun x _ => by
        refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
        by_cases c : x ∈ {x : Fin n → Bool | ∀ i ∈ S, x i = true} <;> simp [Set.indicator, c],
        sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases c : ∀ i ∈ S, x i = true
      · rw [Set.indicator_of_mem (show x ∈ {x : Fin n → Bool | ∀ i ∈ S, x i = true} from c),
          ite_eq_left c, Pi.one_apply, mul_one, ENNReal.toReal_ofReal (h.mass_nonneg x)]
      · rw [Set.indicator_of_notMem (show x ∉ {x : Fin n → Bool | ∀ i ∈ S, x i = true} from c),
          ite_eq_right c, mul_zero, ENNReal.toReal_zero]
    rw [q]
    exact herm_det herm
  · have := hμ.prob
    refine Measure.ext_of_singleton fun x => ?_
    rw [sing, ← one μ hμ x, ofReal_measureReal]

/-! ## Entropies -/

lemma sum_unit (f : (Unit → Bool) → ℝ) : ∑ y, f y = f (fun _ => true) + f (fun _ => false) := by
  rw [Fintype.sum_equiv (Equiv.funUnique Unit Bool) f (fun c => f fun _ => c) fun s => rfl,
    Fintype.sum_bool]

lemma IsDPP.entropy_eq (h : IsDPP μ K) {T : Finset (Fin n)} (e : ι ≃ T) :
    entropy μ T = ∑ w : ι → Bool, negMulLog (mass
      (K.submatrix (fun a => (e a : Fin n)) fun a => (e a : Fin n)) w) := by
  unfold entropy
  refine (Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ fun w => ?_).symm
  refine congrArg negMulLog ?_
  rw [← h.word (e := fun a => (e a : Fin n)) (Subtype.val_injective.comp e.injective)]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Equiv.arrowCongr, Equiv.coe_fn_mk, Function.comp_apply,
    Equiv.refl_apply]
  constructor
  · intro q i; simpa using q (e.symm i)
  · intro q a; simpa using q (e a)

theorem IsDPP.cond_eq (h : IsDPP μ K) {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) (e : ι ≃ S) :
    condEntropy μ i S = Obs eta K (fun a => (e a : Fin n)) i := by
  have inj : Function.Injective (site (fun a => (e a : Fin n)) i) := by
    rintro (a | a) (b | b) q
    · exact congrArg Sum.inl (e.injective (Subtype.val_injective q))
    · exact absurd (show (e a : Fin n) = i from q) fun r => hi (r ▸ (e a).2)
    · exact absurd (show i = (e b : Fin n) from q) fun r => hi (r ▸ (e b).2)
    · rfl
  let E : ι ⊕ Unit ≃ (insert i S : Finset (Fin n)) := Equiv.ofBijective
    (fun a => ⟨site (fun a => (e a : Fin n)) i a, by
      rcases a with a | a
      · exact mem_insert_of_mem (e a).2
      · exact mem_insert_self i S⟩) (by
    refine ⟨fun a b q => inj (congrArg Subtype.val q), ?_⟩
    rintro ⟨j, hj⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨Sum.inr (), rfl⟩
    · exact ⟨Sum.inl (e.symm ⟨j, hj⟩), Subtype.ext (by simp [site])⟩)
  have m (w : ι → Bool) : mass (K.submatrix (fun a => (e a : Fin n)) fun a => (e a : Fin n)) w =
      mass (K.submatrix (site (fun a => (e a : Fin n)) i) (site (fun a => (e a : Fin n)) i))
        (Sum.elim w fun _ => true) +
      mass (K.submatrix (site (fun a => (e a : Fin n)) i) (site (fun a => (e a : Fin n)) i))
        (Sum.elim w fun _ => false) := by
    have := mass_marginal_inl
      (K.submatrix (site (fun a => (e a : Fin n)) i) (site (fun a => (e a : Fin n)) i)) w
    rw [sum_unit] at this
    exact this.symm
  rw [condEntropy, h.entropy_eq E, h.entropy_eq e]
  have s : ∑ w : ι ⊕ Unit → Bool, negMulLog (mass
      (K.submatrix (fun a => (E a : Fin n)) fun a => (E a : Fin n)) w) =
      ∑ w : ι → Bool, ∑ c : Bool, negMulLog (mass (K.submatrix
        (site (fun a => (e a : Fin n)) i) (site (fun a => (e a : Fin n)) i))
          (Sum.elim w fun _ => c)) := by
    rw [← (Equiv.sumArrowEquivProdArrow ι Unit Bool).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun w _ => ?_
    exact Fintype.sum_equiv (Equiv.funUnique Unit Bool) _ _ fun s => rfl
  rw [s, ← sum_sub_distrib, Obs]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_bool, m, eta]

/-! ## The sites before the target -/

/-- The site at distance d + 1 before i, and i itself. -/
def back (i : Fin n) : Fin i.val ⊕ Unit → Fin n :=
  Sum.elim (fun d => ⟨i - 1 - d, by omega⟩) fun _ => i

lemma back_inj (i : Fin n) : Function.Injective (back i) := by
  rintro (a | a) (b | b) q
  · have := congrArg Fin.val q
    simp only [back, Sum.elim_inl] at this
    exact congrArg Sum.inl (Fin.ext (by omega))
  · have := congrArg Fin.val q
    simp only [back, Sum.elim_inl, Sum.elim_inr] at this
    omega
  · have := congrArg Fin.val q
    simp only [back, Sum.elim_inl, Sum.elim_inr] at this
    omega
  · rfl

lemma IsDPP.window (h : IsDPP μ K) (i : Fin n) {w : ℕ} (hw : w ≤ i) :
    condEntropy μ i {j | j < i ∧ (i : ℕ) ≤ j + w} =
      Obs eta (K.submatrix (back i) (back i)) (fun d : Fin w => Sum.inl (Fin.castLE hw d))
        (Sum.inr ()) := by
  let S : Finset (Fin n) := {j | j < i ∧ (i : ℕ) ≤ j + w}
  let e : Fin w ≃ S := Equiv.ofBijective
    (fun d => ⟨back i (Sum.inl (Fin.castLE hw d)), by
      simp only [S, mem_filter, mem_univ, true_and, back, Sum.elim_inl, Fin.lt_def]
      have := d.2
      simp only [Fin.val_castLE]
      omega⟩) (by
    refine ⟨fun a b q => ?_, fun ⟨j, hj⟩ => ?_⟩
    · have q : back i (Sum.inl (Fin.castLE hw a)) = back i (Sum.inl (Fin.castLE hw b)) :=
        congrArg Subtype.val q
      simpa using back_inj i q
    · simp only [S, mem_filter, mem_univ, true_and, Fin.lt_def] at hj
      exact ⟨⟨i - 1 - j, by omega⟩, Subtype.ext (Fin.ext (by simp [back]; omega))⟩)
  rw [obs_sub]
  exact h.cond_eq (by simp [S]) e

/-- The loss as a difference of two averages. -/
theorem IsDPP.loss_eq (h : IsDPP μ K) (i : Fin n) {w : ℕ} (hw : w ≤ i) : loss μ i w =
    Obs eta (K.submatrix (back i) (back i)) (fun d : Fin w => Sum.inl (Fin.castLE hw d))
      (Sum.inr ()) -
    Obs eta (K.submatrix (back i) (back i)) (fun d : Fin i.val => Sum.inl (Fin.castLE le_rfl d))
      (Sum.inr ()) := by
  rw [loss, h.window i hw, ← h.window i le_rfl]
  congr 2
  ext j
  simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
  omega

/-- A window that contains the whole past loses nothing. -/
lemma loss_zero (μ : Measure (Fin n → Bool)) (i : Fin n) {w : ℕ} (hw : i ≤ w) : loss μ i w = 0 := by
  rw [loss, sub_eq_zero]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  omega

end Bandwidth
