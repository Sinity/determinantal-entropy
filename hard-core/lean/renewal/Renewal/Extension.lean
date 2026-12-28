import Renewal.Definition
import Renewal.Law
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-! # The two-sided stationary renewal process

After distance three the pair probabilities are constant. Hence the renewal set started at the
origin is already stationary from site three on, and its windows form a projective family. -/

open MeasureTheory ProbabilityTheory

namespace Renewal

/-- The coordinate process on two-sided configurations. -/
def coord (i : ℤ) (x : ℤ → Bool) : Bool := x i

variable {a p : ℝ}

lemma moment_nonneg (ha : 0 ≤ a) (hp : 0 ≤ p) (S : Finset ℤ) : 0 ≤ moment a p S := by
  refine Finset.prod_nonneg fun i _ => ?_
  unfold factor
  split_ifs <;> first | exact le_rfl | assumption

/-- Finite windows of the stationary law. -/
lemma Feasible.window (h : Feasible a p) (J : Finset ℤ) :
    ∃ Q : Measure (J → Bool), IsProbabilityMeasure Q ∧ ∀ S : Finset J,
      Q (ones S) = ENNReal.ofReal (moment a p (S.map (Function.Embedding.subtype _))) := by
  have := h.probability
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ i ∈ J, 3 ≤ i + N := by
    refine ⟨3 + ∑ i ∈ J, |i|, fun i hi => ?_⟩
    have h1 : |i| ≤ ∑ i ∈ J, |i| := Finset.single_le_sum (fun i _ => abs_nonneg i) hi
    have h2 := neg_abs_le i
    linarith
  let f (g : ℕ → ℕ) (i : J) : Bool := points g (i.1 + N).toNat
  have mf : Measurable f := Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_points
  refine ⟨(walk (gapLaw a p)).map f, (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance, fun S => ?_⟩
  rw [Measure.map_apply mf (measurableSet_ones S)]
  let T := S.map (Function.Embedding.subtype (· ∈ J))
  have hT : ∀ i ∈ T, i ∈ J := fun i hi => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi; exact j.2
  have e : f ⁻¹' ones S = {g | ∀ i ∈ translate N T, points g i.toNat = true} := by
    ext g
    simp only [Set.mem_preimage, mem_ones, Set.mem_ofPred_eq, mem_translate]
    constructor
    · intro H i hi
      obtain ⟨j, hj, e⟩ := Finset.mem_map.mp hi
      have := H j hj
      simp only [Function.Embedding.subtype_apply] at e
      simpa [f, e] using this
    · intro H i hi
      have := H (i.1 + N) (by simpa [T] using hi)
      exact this
  have far : ∀ i ∈ translate N T, 3 ≤ i := fun i hi => by
    have := hN _ (hT _ (mem_translate.mp hi)); omega
  have m := h.walk_moment (translate N T) fun i hi => by have := far i hi; omega
  rw [moment_insert fun s hs => by have := far s hs; omega, moment_translate] at m
  have h1 : (1 : ℤ) ∉ translate N T := fun H => by have := far 1 H; omega
  have h2 : (2 : ℤ) ∉ translate N T := fun H => by have := far 2 H; omega
  have w : factor a p (translate N T) 0 = p := by
    rw [factor, zero_add, zero_add, ite_eq_right h1, ite_eq_right h2]
  rw [w] at m
  rw [e, ← ofReal_measureReal, mul_left_cancel₀ h.pos.ne' m]

/-- Existence of a two-sided law with the moments of the paper. -/
theorem Feasible.exists_law (h : Feasible a p) :
    ∃ ν : Measure (ℤ → Bool), IsProbabilityMeasure ν ∧
      ∀ S : Finset ℤ, ν (ones S) = ENNReal.ofReal (moment a p S) := by
  choose Q hQ m using h.window
  have proj : IsProjectiveMeasureFamily (α := fun _ : ℤ => Bool) Q := by
    intro I J hJ
    have mr := Finset.measurable_restrict₂ (X := fun _ : ℤ => Bool) hJ
    refine ext_ones fun S => ?_
    rw [Measure.map_apply mr (measurableSet_ones S), m]
    let c : J ↪ I := ⟨fun i => ⟨i.1, hJ i.2⟩, fun i j e => Subtype.ext (congrArg (fun z : I => z.1) e)⟩
    have e : Finset.restrict₂ (π := fun _ : ℤ => Bool) hJ ⁻¹' ones S = ones (S.map c) := by
      ext x
      simp only [Set.mem_preimage, mem_ones, Finset.mem_map]
      constructor
      · rintro H _ ⟨j, hj, rfl⟩
        exact H j hj
      · exact fun H j hj => H (c j) ⟨j, hj, rfl⟩
    rw [e, m, Finset.map_map]
    rfl
  have lim := isProjectiveLimit_projectiveLimit proj
  refine ⟨projectiveLimit _ proj, inferInstance, fun S => ?_⟩
  have e : ones S = S.restrict (π := fun _ : ℤ => Bool) ⁻¹' ones Finset.univ := by
    ext x; simp [ones]
  rw [e, ← Measure.map_apply (Finset.measurable_restrict (X := fun _ : ℤ => Bool) S)
    (measurableSet_ones _), lim S, m]
  congr 2
  ext i; simp

variable {ν : Measure (ℤ → Bool)}

/-- A law with these moments is stationary, two-dependent and hard-core. -/
theorem hardCore_of_moments (ha : 0 ≤ a) (hp : 0 ≤ p) [IsProbabilityMeasure ν]
    (m : ∀ S : Finset ℤ, ν (ones S) = ENNReal.ofReal (moment a p S)) : HardCore coord ν where
  probability := inferInstance
  measurable i := measurable_pi_apply i
  stationary k := by
    have mk : Measurable fun (x : ℤ → Bool) i => coord (i + k) x :=
      Measurable.of_eval fun i => measurable_pi_apply (i + k)
    have m0 : Measurable fun (x : ℤ → Bool) i => coord i x :=
      Measurable.of_eval fun i => measurable_pi_apply i
    have := (Measure.isProbabilityMeasure_map_iff (μ := ν) mk.aemeasurable).mpr inferInstance
    refine ext_ones fun S => ?_
    rw [Measure.map_apply mk (measurableSet_ones S), Measure.map_apply m0 (measurableSet_ones S)]
    have e : (fun (x : ℤ → Bool) i => coord (i + k) x) ⁻¹' ones S = ones (translate k S) := by
      ext x
      simp only [Set.mem_preimage, mem_ones, mem_translate, coord]
      exact ⟨fun H i hi => by simpa using H (i - k) hi, fun H i hi => H (i + k) (by simpa using hi)⟩
    rw [e, m, moment_translate, ← m]
    rfl
  exclusion i := by
    have e : ν (ones {i, i + 1}) = 0 := by
      rw [m, moment, Finset.prod_eq_zero (i := i) (by simp)]
      · simp
      · simp [factor]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp e] with x hx H
    exact hx (by simpa [ones, coord] using H)
  independent S T d := by
    refine indepFun_ones (Measurable.of_eval fun i => measurable_pi_apply i.1)
      (Measurable.of_eval fun i => measurable_pi_apply i.1) fun A B => ?_
    let A' := A.map (Function.Embedding.subtype (· ∈ S))
    let B' := B.map (Function.Embedding.subtype (· ∈ T))
    have eA : (fun (x : ℤ → Bool) (s : S) => coord s.1 x) ⁻¹' ones A = ones A' := by
      ext x; simp [ones, A', coord]
    have eB : (fun (x : ℤ → Bool) (s : T) => coord s.1 x) ⁻¹' ones B = ones B' := by
      ext x; simp [ones, B', coord]
    have far : ∀ s ∈ A', ∀ t ∈ B', 3 ≤ |s - t| := fun s hs t ht => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hs
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp ht
      exact d _ u.2 _ v.2
    rw [eA, eB, ones_inter, m, m, m, moment_union far, ENNReal.ofReal_mul (moment_nonneg ha hp _)]

/-- Under the conditional law the points to the right form a renewal set with the gap law of the
paper. -/
theorem Feasible.palm_right (h : Feasible a p) [IsProbabilityMeasure ν]
    (m : ∀ S : Finset ℤ, ν (ones S) = ENNReal.ofReal (moment a p S)) :
    haveI := h.probability
    (palm coord ν).map (right coord) = (walk (gapLaw a p)).map points := by
  have := h.probability
  have m0 : MeasurableSet {x : ℤ → Bool | coord 0 x = true} :=
    (show Measurable (coord 0) from measurable_pi_apply 0) (measurableSet_singleton true)
  have mh : Measurable (right coord) := Measurable.of_eval fun n => measurable_pi_apply (n : ℤ)
  have mass : ν {x | coord 0 x = true} = ENNReal.ofReal p := by
    have : ({x | coord 0 x = true} : Set (ℤ → Bool)) = ones {0} := by ext x; simp [ones, coord]
    rw [this, m]; simp [moment, factor]
  have hne : ENNReal.ofReal p ≠ 0 := by simpa using h.pos
  have : IsProbabilityMeasure (palm coord ν) := by
    refine cond_isProbabilityMeasure ?_
    rw [mass]; exact hne
  have := (Measure.isProbabilityMeasure_map_iff (μ := palm coord ν) mh.aemeasurable).mpr inferInstance
  refine ext_ones fun S => ?_
  rw [Measure.map_apply mh (measurableSet_ones S),
    Measure.map_apply measurable_points (measurableSet_ones S)]
  let T : Finset ℤ := (S.erase 0).map ⟨fun n : ℕ => (n : ℤ), Nat.cast_injective⟩
  have pT : ∀ i ∈ T, 0 < i := fun i hi => by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hi
    have := Finset.ne_of_mem_erase hn
    simp only [Function.Embedding.coeFn_mk]; omega
  have e1 : ({x | coord 0 x = true} ∩ right coord ⁻¹' ones S : Set (ℤ → Bool)) = ones (insert 0 T) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, mem_ones, right, coord, T,
      Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_erase]
    constructor
    · rintro ⟨h0, H⟩ i (rfl | ⟨n, ⟨_, hn⟩, rfl⟩)
      · exact h0
      · exact H n hn
    · intro H
      refine ⟨H 0 (.inl rfl), fun n hn => ?_⟩
      rcases eq_or_ne n 0 with rfl | hn0
      · exact H _ (.inl rfl)
      · exact H n (.inr ⟨n, ⟨hn0, hn⟩, rfl⟩)
  have e2 : points ⁻¹' ones S = {g | ∀ i ∈ T, points g i.toNat = true} := by
    ext g
    simp only [Set.mem_preimage, mem_ones, Set.mem_ofPred_eq, T, Finset.mem_map,
      Function.Embedding.coeFn_mk, Finset.mem_erase]
    constructor
    · rintro H i ⟨n, ⟨_, hn⟩, rfl⟩
      exact H n hn
    · intro H n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · exact points_zero g
      · exact H n ⟨n, ⟨hn0, hn⟩, rfl⟩
  rw [palm, cond_apply m0, mass, e1, m, ← h.walk_moment T pT, e2,
    ENNReal.ofReal_mul h.pos.le, ofReal_measureReal, ← mul_assoc,
    ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_mul]

/-- Sufficiency. Nonnegative first-return coefficients are realized by a renewal. -/
theorem Feasible.isRenewal (h : Feasible a p) [IsProbabilityMeasure ν]
    (m : ∀ S : Finset ℤ, ν (ones S) = ENNReal.ofReal (moment a p S)) :
    IsRenewal coord ν ∧ density coord ν = p ∧
      (palm coord ν).map (spacing coord 0) = gapLaw a p := by
  have := h.probability
  have hc := hardCore_of_moments h.a_nonneg h.pos.le m
  have mass : ν {x | coord 0 x = true} = ENNReal.ofReal p := by
    have : ({x | coord 0 x = true} : Set (ℤ → Bool)) = ones {0} := by ext x; simp [ones, coord]
    rw [this, m]; simp [moment, factor]
  have dens : density coord ν = p := by
    rw [density, Measure.real, mass, ENNReal.toReal_ofReal h.pos.le]
  obtain ⟨r, l⟩ := hc.isRenewal_of_points (dens ▸ h.pos) (gapLaw a p)
    (by rw [gapLaw_singleton]; simp [gap]) (h.palm_right m)
  exact ⟨r, dens, l⟩

end Renewal
