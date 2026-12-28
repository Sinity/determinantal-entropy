import Renewal.Necessity

/-! # There are infinitely many points to the right

The value zero of `gaps`, which marks the absence of a further point, has probability zero. -/

open MeasureTheory ProbabilityTheory

namespace Renewal

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → Bool} {μ : Measure Ω}

/-- The sites `n + 1, n + 4, …` are independent with density `p`. -/
lemma HardCore.empty_prob (h : HardCore X μ) (n : ℤ) (K : ℕ) :
    μ.real {ω | ∀ j < K, X (n + 1 + 3 * j) ω = false} = (1 - density X μ) ^ K := by
  have := h.probability
  induction K with
  | zero => simp
  | succ K ih =>
    let S : Set ℤ := {i | ∃ j : ℕ, j < K ∧ i = n + 1 + 3 * j}
    let T : Set ℤ := {n + 1 + 3 * K}
    have ind := h.independent S T (by
      rintro _ ⟨j, hj, rfl⟩ _ rfl
      rw [le_abs]; right; omega)
    let A : Set (S → Bool) := {y | ∀ j, ∀ hj : j < K, y ⟨n + 1 + 3 * j, j, hj, rfl⟩ = false}
    let B : Set (T → Bool) := {y | y ⟨n + 1 + 3 * K, rfl⟩ = false}
    have mA : MeasurableSet A := by
      have : A = ⋂ j, ⋂ hj : j < K, (fun y : S → Bool => y ⟨n + 1 + 3 * j, j, hj, rfl⟩) ⁻¹' {false} := by
        ext y; simp [A]
      rw [this]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
        (measurable_pi_apply _) (measurableSet_singleton false)
    have mB : MeasurableSet B :=
      (show Measurable fun y : T → Bool => y ⟨n + 1 + 3 * K, rfl⟩ from measurable_pi_apply _)
        (measurableSet_singleton false)
    have e := ind.measure_inter_preimage_eq_mul A B mA mB
    have eA : (fun ω (s : S) => X s ω) ⁻¹' A = {ω | ∀ j < K, X (n + 1 + 3 * j) ω = false} := by
      ext ω; simp [A]
    have eB : (fun ω (s : T) => X s ω) ⁻¹' B = {ω | X (n + 1 + 3 * K) ω = false} := by
      ext ω; simp [B]
    have eU : {ω | ∀ j < K + 1, X (n + 1 + 3 * j) ω = false} =
        {ω | ∀ j < K, X (n + 1 + 3 * j) ω = false} ∩ {ω | X (n + 1 + 3 * K) ω = false} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · exact fun H => ⟨fun j hj => H j (by omega), by simpa using H K (by omega)⟩
      · rintro ⟨H1, H2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact H1 j hj
        · exact H2
    have one : μ.real {ω | X (n + 1 + 3 * K) ω = false} = 1 - density X μ := by
      have c : {ω | X (n + 1 + 3 * K) ω = false} = {ω | X (n + 1 + 3 * K) ω = true}ᶜ := by
        ext ω; simp
      have ms : MeasurableSet {ω | X (n + 1 + 3 * K) ω = true} :=
        h.measurable _ (measurableSet_singleton true)
      rw [c, probReal_compl_eq_one_sub ms]
      have t := h.mom_translate (n + 1 + 3 * K) {0}
      have s : translate (n + 1 + 3 * K) {0} = {n + 1 + 3 * K} := by ext i; simp; omega
      rw [s] at t
      simp only [mom, Finset.mem_singleton, forall_eq] at t
      rw [t, density]
    rw [eA, eB, ← eU] at e
    have := congrArg ENNReal.toReal e
    rw [ENNReal.toReal_mul] at this
    change μ.real _ = μ.real _ * μ.real _ at this
    rw [this, ih, one, pow_succ]

/-- Almost surely every site has a point to its right. -/
theorem HardCore.infinite_points (h : HardCore X μ) (pos : 0 < density X μ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, ∃ m : ℕ, n < m ∧ X m ω = true := by
  have := h.probability
  refine ae_all_iff.mpr fun n => ?_
  have zero : μ {ω | ∀ m : ℕ, n < m → X m ω = false} = 0 := by
    rw [← measureReal_eq_zero_iff]
    refine le_antisymm ?_ measureReal_nonneg
    have d1 : density X μ ≤ 1 := measureReal_le_one
    have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - density X μ) (by linarith) (by linarith)
    refine ge_of_tendsto' lim fun K => ?_
    rw [← h.empty_prob n K]
    refine measureReal_mono fun ω H j _ => ?_
    have := H (n + 1 + 3 * j) (by omega)
    push_cast at this
    exact this
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp zero] with ω hω
  by_contra hc
  refine hω fun m hm => ?_
  by_contra hx
  exact hc ⟨m, hm, by simpa using hx⟩

/-- The same under the conditional law. -/
theorem HardCore.palm_infinite_points (h : HardCore X μ) (pos : 0 < density X μ) :
    ∀ᵐ ω ∂palm X μ, X 0 ω = true ∧ ∀ n : ℕ, ∃ m : ℕ, n < m ∧ X m ω = true := by
  have m0 : MeasurableSet {ω | X 0 ω = true} := h.measurable 0 (measurableSet_singleton true)
  filter_upwards [ae_cond_mem m0, cond_absolutelyContinuous.ae_le (h.infinite_points pos)] with ω h0 h1
  exact ⟨h0, h1⟩

/-- Almost surely the spacings are the differences of the successive points `0 = t 0 < t 1 < …` to the
right of the origin. -/
theorem HardCore.spacing_spec (h : HardCore X μ) (pos : 0 < density X μ) :
    ∀ᵐ ω ∂palm X μ, ∃ t : ℕ → ℕ, StrictMono t ∧ t 0 = 0 ∧ (∀ n : ℕ, X n ω = true ↔ ∃ k, t k = n) ∧
      ∀ k, spacing X k ω = t (k + 1) - t k := by
  filter_upwards [h.palm_infinite_points pos] with ω hω
  have inf : {n : ℕ | X n ω = true}.Infinite := Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => by
    obtain ⟨m, hm, hx⟩ := hω.2 b
    exact (hb hx).not_gt hm
  refine ⟨Nat.nth fun n : ℕ => X n ω = true, Nat.nth_strictMono inf, ?_, fun n => ?_, fun k => rfl⟩
  · have := Nat.nth_count (p := fun n : ℕ => X n ω = true) hω.1
    rwa [Nat.count_zero] at this
  · have := Set.ext_iff.mp (Nat.range_nth_of_infinite inf) n
    exact this.symm

/-- Almost surely all gaps are positive, so that none of them is undefined. -/
theorem HardCore.spacing_pos (h : HardCore X μ) (pos : 0 < density X μ) :
    ∀ᵐ ω ∂palm X μ, ∀ k, 0 < spacing X k ω := by
  filter_upwards [h.spacing_spec pos] with ω ⟨t, mono, _, _, e⟩ k
  rw [e]
  exact Nat.sub_pos_of_lt (mono (Nat.lt_add_one k))

end Renewal
