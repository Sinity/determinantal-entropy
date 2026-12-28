import Renewal.Moments
import Renewal.Process

/-! # Inequalities forced on a stationary two-dependent hard-core process -/

open MeasureTheory ProbabilityTheory

namespace Renewal

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → Bool} {μ : Measure Ω}

/-- Probability of points at every site of `S`. -/
noncomputable def mom (X : ℤ → Ω → Bool) (μ : Measure Ω) (S : Finset ℤ) : ℝ :=
  μ.real {ω | ∀ i ∈ S, X i ω = true}

/-- Indicator of points at every site of `S`. -/
noncomputable def ind (X : ℤ → Ω → Bool) (S : Finset ℤ) (ω : Ω) : ℝ :=
  if ∀ i ∈ S, X i ω = true then 1 else 0

omit [MeasurableSpace Ω] in
lemma ind_union (S T : Finset ℤ) (ω : Ω) : ind X (S ∪ T) ω = ind X S ω * ind X T ω := by
  have : (∀ i ∈ S ∪ T, X i ω = true) ↔ (∀ i ∈ S, X i ω = true) ∧ ∀ i ∈ T, X i ω = true := by
    simp only [Finset.mem_union]
    exact ⟨fun h => ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩,
      fun h i hi => hi.elim (h.1 i) (h.2 i)⟩
  unfold ind
  by_cases h1 : ∀ i ∈ S, X i ω = true
  · by_cases h2 : ∀ i ∈ T, X i ω = true
    · rw [ite_eq_left (this.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, one_mul]
    · rw [ite_eq_right fun H => h2 (this.mp H).2, ite_eq_right h2, mul_zero]
  · rw [ite_eq_right fun H => h1 (this.mp H).1, ite_eq_right h1, zero_mul]

omit [MeasurableSpace Ω] in
lemma ind_nonneg (S : Finset ℤ) (ω : Ω) : 0 ≤ ind X S ω := by unfold ind; split <;> norm_num
omit [MeasurableSpace Ω] in
lemma ind_le_one (S : Finset ℤ) (ω : Ω) : ind X S ω ≤ 1 := by unfold ind; split <;> norm_num

namespace HardCore

lemma measurable_family (h : HardCore X μ) : Measurable fun ω i => X i ω :=
  Measurable.of_eval h.measurable

lemma measurableSet_event (h : HardCore X μ) (S : Finset ℤ) :
    MeasurableSet {ω | ∀ i ∈ S, X i ω = true} :=
  h.measurable_family (measurableSet_ones S)

lemma integrable_ind (h : HardCore X μ) (S : Finset ℤ) : Integrable (ind X S) μ := by
  have := h.probability
  have : ind X S = {ω | ∀ i ∈ S, X i ω = true}.indicator fun _ => (1 : ℝ) := by
    funext ω; simp [ind, Set.indicator_apply]
  rw [this]
  exact (integrable_const _).indicator (h.measurableSet_event S)

lemma integral_ind (h : HardCore X μ) (S : Finset ℤ) : ∫ ω, ind X S ω ∂μ = mom X μ S := by
  have := h.probability
  have : ind X S = {ω | ∀ i ∈ S, X i ω = true}.indicator fun _ => (1 : ℝ) := by
    funext ω; simp [ind, Set.indicator_apply]
  rw [this, integral_indicator_const _ (h.measurableSet_event S)]
  simp [mom]

lemma mom_empty (h : HardCore X μ) : mom X μ ∅ = 1 := by
  have := h.probability
  simp [mom]

lemma mom_nonneg (S : Finset ℤ) : 0 ≤ mom X μ S := measureReal_nonneg

lemma mom_translate (h : HardCore X μ) (k : ℤ) (S : Finset ℤ) :
    mom X μ (translate k S) = mom X μ S := by
  have e := h.stationary k
  have m : Measurable fun ω i => X (i + k) ω := Measurable.of_eval fun i => h.measurable (i + k)
  have := congrArg (fun ν : Measure (ℤ → Bool) => ν (ones S)) e
  simp only [Measure.map_apply m (measurableSet_ones S),
    Measure.map_apply h.measurable_family (measurableSet_ones S)] at this
  have s : {ω | ∀ i ∈ translate k S, X i ω = true} = (fun ω i => X (i + k) ω) ⁻¹' ones S := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_translate, Set.mem_preimage, mem_ones]
    exact ⟨fun H i hi => H (i + k) (by simpa using hi), fun H i hi => by simpa using H (i - k) hi⟩
  unfold mom Measure.real
  rw [s, this]
  rfl

lemma mom_union (h : HardCore X μ) {S T : Finset ℤ} (d : ∀ s ∈ S, ∀ t ∈ T, 3 ≤ |s - t|) :
    mom X μ (S ∪ T) = mom X μ S * mom X μ T := by
  have ind := h.independent S T d
  have full (U : Finset ℤ) : MeasurableSet {y : ↥(U : Set ℤ) → Bool | ∀ i, y i = true} := by
    have : {y : ↥(U : Set ℤ) → Bool | ∀ i, y i = true} = ones Finset.univ := by ext y; simp [ones]
    rw [this]
    exact measurableSet_ones _
  have := ind.measure_inter_preimage_eq_mul _ _ (full S) (full T)
  have eS : (fun ω (s : ↥(S : Set ℤ)) => X s ω) ⁻¹' {y | ∀ i, y i = true} =
      {ω | ∀ i ∈ S, X i ω = true} := by ext ω; simp
  have eT : (fun ω (s : ↥(T : Set ℤ)) => X s ω) ⁻¹' {y | ∀ i, y i = true} =
      {ω | ∀ i ∈ T, X i ω = true} := by ext ω; simp
  rw [eS, eT] at this
  have eU : {ω | ∀ i ∈ S ∪ T, X i ω = true} =
      {ω | ∀ i ∈ S, X i ω = true} ∩ {ω | ∀ i ∈ T, X i ω = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_union, Set.mem_inter_iff]
    exact ⟨fun H => ⟨fun i hi => H i (.inl hi), fun i hi => H i (.inr hi)⟩,
      fun H i hi => hi.elim (H.1 i) (H.2 i)⟩
  unfold mom Measure.real
  rw [eU, this, ENNReal.toReal_mul]

lemma mom_adjacent (h : HardCore X μ) {S : Finset ℤ} {i : ℤ} (h0 : i ∈ S) (h1 : i + 1 ∈ S) :
    mom X μ S = 0 := by
  unfold mom Measure.real
  rw [measure_eq_zero_iff_ae_notMem.mpr, ENNReal.toReal_zero]
  filter_upwards [h.exclusion i] with ω hω H
  exact hω ⟨H i h0, H (i + 1) h1⟩

end HardCore

/-! ## Runs of points at distance two -/

/-- The sites `i, i + 2, …, i + 2k`. -/
def run (i : ℤ) (k : ℕ) : Finset ℤ := {x ∈ Finset.Icc i (i + 2 * k) | 2 ∣ x - i}

@[simp] lemma mem_run {i x : ℤ} {k : ℕ} : x ∈ run i k ↔ i ≤ x ∧ x ≤ i + 2 * k ∧ 2 ∣ x - i := by
  simp [run, and_assoc]

lemma run_zero (i : ℤ) : run i 0 = {i} := by ext x; simp; omega

lemma run_translate (i : ℤ) (k : ℕ) : run i k = translate i (run 0 k) := by
  ext x; simp only [mem_run, mem_translate]; omega

lemma moment_run (a p : ℝ) (i : ℤ) (k : ℕ) : moment a p (run i k) = p * a ^ k := by
  induction k generalizing i with
  | zero => rw [run_zero]; simp [moment, factor]
  | succ k ih =>
    have e : run i (k + 1) = insert i (run (i + 2) k) := by
      ext x; simp only [mem_run, Finset.mem_insert]; push_cast; omega
    rw [e, moment_insert (fun s hs => by simp only [mem_run] at hs; omega), ih]
    have h1 : i + 1 ∉ run (i + 2) k := by simp only [mem_run]; omega
    have h2 : i + 2 ∈ run (i + 2) k := by simp only [mem_run]; omega
    rw [factor, ite_eq_right h1, ite_eq_left h2]; ring

/-- Two-dependence, exclusion and the probabilities of runs determine all moments. -/
theorem HardCore.mom_eq (h : HardCore X μ) {a p : ℝ} (hr : ∀ k, mom X μ (run 0 k) = p * a ^ k)
    (S : Finset ℤ) : mom X μ S = moment a p S := by
  have hr' (i : ℤ) (k : ℕ) : mom X μ (run i k) = p * a ^ k := by
    rw [run_translate, h.mom_translate, hr]
  have key : ∀ (n : ℕ) (T : Finset ℤ), T.card = n → ∀ (i : ℤ) (k : ℕ), (∀ t ∈ T, i + 2 * k < t) →
      mom X μ (run i k ∪ T) = moment a p (run i k ∪ T) := by
    intro n
    induction n with
    | zero =>
      intro T hT i k _
      rw [Finset.card_eq_zero.mp hT, Finset.union_empty, hr', moment_run]
    | succ n ih =>
      intro T hT i k hk
      have ne : T.Nonempty := Finset.card_pos.mp (by omega)
      let j := T.min' ne
      have hj : j ∈ T := T.min'_mem ne
      have hl : ∀ t ∈ T, j ≤ t := fun t ht => T.min'_le t ht
      have card : (T.erase j).card = n := by rw [Finset.card_erase_of_mem hj, hT]; rfl
      have gt : ∀ t ∈ T.erase j, j < t := fun t ht =>
        lt_of_le_of_ne (hl t (Finset.mem_of_mem_erase ht)) (Finset.ne_of_mem_erase ht).symm
      have base := hk j hj
      rcases (by omega : j = i + 2 * k + 1 ∨ j = i + 2 * k + 2 ∨ i + 2 * k + 3 ≤ j) with e | e | e
      · have m1 : i + 2 * k ∈ run i k ∪ T := by
          refine Finset.mem_union_left _ ?_; simp only [mem_run]; omega
        have m2 : i + 2 * k + 1 ∈ run i k ∪ T := Finset.mem_union_right _ (e ▸ hj)
        rw [h.mom_adjacent m1 m2, moment, Finset.prod_eq_zero m1]
        simp [factor, m2]
      · have eq : run i k ∪ T = run i (k + 1) ∪ T.erase j := by
          ext x
          simp only [Finset.mem_union, mem_run, Finset.mem_erase]
          push_cast
          constructor
          · rintro (H | H)
            · left; omega
            · by_cases hx : x = j
              · left; omega
              · exact .inr ⟨hx, H⟩
          · rintro (H | H)
            · by_cases hx : x = j
              · exact .inr (hx ▸ hj)
              · left; omega
            · exact .inr H.2
        rw [eq]
        refine ih _ card i (k + 1) fun t ht => ?_
        have := gt t ht; push_cast; omega
      · have far : ∀ s ∈ run i k, ∀ t ∈ T, 3 ≤ |s - t| := fun s hs t ht => by
          have := hl t ht
          simp only [mem_run] at hs
          rw [le_abs]; right; omega
        have eq : T = run j 0 ∪ T.erase j := by
          rw [run_zero]
          ext x
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          by_cases hx : x = j
          · simp [hx, hj]
          · simp [hx]
        have hT' := ih _ card j 0 fun t ht => by have := gt t ht; push_cast; omega
        rw [← eq] at hT'
        rw [h.mom_union far, moment_union far, hr', moment_run, hT']
  rcases S.eq_empty_or_nonempty with rfl | ne
  · rw [h.mom_empty, moment_empty]
  · have hj := S.min'_mem ne
    have eq : S = run (S.min' ne) 0 ∪ S.erase (S.min' ne) := by
      rw [run_zero]
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
      by_cases hx : x = S.min' ne
      · simp [hx, hj]
      · simp [hx]
    rw [eq]
    refine key _ _ rfl _ 0 fun t ht => ?_
    have := lt_of_le_of_ne (S.min'_le t (Finset.mem_of_mem_erase ht)) (Finset.ne_of_mem_erase ht).symm
    push_cast; omega

end Renewal
