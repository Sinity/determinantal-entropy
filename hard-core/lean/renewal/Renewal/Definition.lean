import Renewal.Points
import Renewal.Walk

/-! # Two descriptions of a renewal

`IsRenewal` reads the gaps off the configuration. Equivalently, conditional on a point at the origin,
the points to the right of it have the law of `{0, g 0, g 0 + g 1, …}` for independent positive `g j`
with a common law. -/

open MeasureTheory ProbabilityTheory

namespace Renewal

/-- An infinite set containing zero is the renewal set of its successive gaps. -/
lemma points_gaps {y : ℕ → Bool} (h0 : y 0 = true) (inf : {n | y n = true}.Infinite) :
    points (fun k => gaps y k) = y := by
  have first : Nat.nth (fun n => y n = true) 0 = 0 := by
    have := Nat.nth_count (p := fun n => y n = true) h0
    rwa [Nat.count_zero] at this
  have sum (m : ℕ) : ∑ j ∈ Finset.range m, gaps y j = Nat.nth (fun n => y n = true) m := by
    induction m with
    | zero => simp [first]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, gaps]
      have := Nat.nth_strictMono inf (Nat.lt_add_one m)
      omega
  funext n
  rw [Bool.eq_iff_iff, points_iff]
  simp only [sum]
  constructor
  · rintro ⟨m, rfl⟩
    exact Nat.nth_mem_of_infinite inf m
  · intro hn
    have : n ∈ Set.range (Nat.nth fun n => y n = true) := by
      rw [Nat.range_nth_of_infinite inf]; exact hn
    exact this

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → Bool} {μ : Measure Ω}

lemma HardCore.palm_probability (h : HardCore X μ) (pos : 0 < density X μ) :
    IsProbabilityMeasure (palm X μ) := by
  have := h.probability
  refine cond_isProbabilityMeasure fun z => pos.ne' ?_
  rw [density, Measure.real, z, ENNReal.toReal_zero]

/-- The points at `0, 1, 2, …`. -/
def right (X : ℤ → Ω → Bool) (ω : Ω) (n : ℕ) : Bool := X n ω

lemma HardCore.measurable_right (h : HardCore X μ) : Measurable (right X) :=
  Measurable.of_eval fun n => h.measurable n

/-- Conditional on a point at the origin, the points to the right are those of their gaps. -/
lemma HardCore.right_eq (h : HardCore X μ) (pos : 0 < density X μ) :
    right X =ᵐ[palm X μ] fun ω => points fun k => spacing X k ω := by
  filter_upwards [h.palm_infinite_points pos] with ω hω
  have inf : {n : ℕ | X n ω = true}.Infinite := Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => by
    obtain ⟨m, hm, hx⟩ := hω.2 b
    exact (hb hx).not_gt hm
  exact (points_gaps (y := fun n : ℕ => X n ω) hω.1 inf).symm

/-- If the points to the right form a renewal set with gap law `F`, the process is a renewal and `F`
is the law of its gaps. -/
theorem HardCore.isRenewal_of_points (h : HardCore X μ) (pos : 0 < density X μ) (F : Measure ℕ)
    [IsProbabilityMeasure F] (h0 : F {0} = 0)
    (e : (palm X μ).map (right X) = (Measure.infinitePi fun _ : ℕ => F).map points) :
    IsRenewal X μ ∧ (palm X μ).map (spacing X 0) = F := by
  have := h.palm_probability pos
  have ms := measurable_spacing h.measurable
  have mj : Measurable fun ω k => spacing X k ω := Measurable.of_eval ms
  have mg : Measurable fun (y : ℕ → Bool) k => gaps y k := Measurable.of_eval measurable_gaps
  have joint : (palm X μ).map (fun ω k => spacing X k ω) = Measure.infinitePi fun _ => F := by
    have := map_gaps_points F h0
    rw [walk, ← e, Measure.map_map mg h.measurable_right] at this
    exact this
  have marg (k : ℕ) : (palm X μ).map (spacing X k) = F := by
    have c : spacing X k = (fun g : ℕ → ℕ => g k) ∘ fun ω k => spacing X k ω := rfl
    rw [c, ← Measure.map_map (measurable_pi_apply k) mj, joint]
    exact Measure.infinitePi_map_eval (fun _ : ℕ => F) k
  refine ⟨{ h with
    positive := pos
    independent_gaps := ?_
    identical_gaps := fun k => ⟨(ms k).aemeasurable, (ms 0).aemeasurable, by rw [marg, marg]⟩ },
    marg 0⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map ms, joint]
  simp only [marg]

/-- The points to the right of a renewal form a renewal set with its gap law. -/
theorem IsRenewal.points (h : IsRenewal X μ) :
    (palm X μ).map (spacing X 0) {0} = 0 ∧
      (palm X μ).map (right X) =
        (Measure.infinitePi fun _ : ℕ => (palm X μ).map (spacing X 0)).map points := by
  have := h.palm_probability h.positive
  have ms := measurable_spacing h.measurable
  have mj : Measurable fun ω k => spacing X k ω := Measurable.of_eval ms
  constructor
  · rw [Measure.map_apply (ms 0) (measurableSet_singleton 0)]
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [h.spacing_pos h.positive] with ω hω e
    exact (hω 0).ne' e
  · have joint : (palm X μ).map (fun ω k => spacing X k ω) =
        Measure.infinitePi fun _ => (palm X μ).map (spacing X 0) := by
      rw [(iIndepFun_iff_map_fun_eq_infinitePi_map ms).mp h.independent_gaps]
      congr 1
      funext k
      exact (h.identical_gaps k).map_eq
    rw [Measure.map_congr (h.right_eq h.positive), ← joint, Measure.map_map measurable_points mj]
    rfl

/-- The two descriptions agree. -/
theorem isRenewal_iff :
    IsRenewal X μ ↔ HardCore X μ ∧ 0 < density X μ ∧ ∃ F : Measure ℕ, IsProbabilityMeasure F ∧
      F {0} = 0 ∧ (palm X μ).map (right X) = (Measure.infinitePi fun _ : ℕ => F).map points := by
  constructor
  · intro h
    have := h.palm_probability h.positive
    refine ⟨h.toHardCore, h.positive, _, ?_, h.points⟩
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_spacing h.measurable 0).aemeasurable).mpr inferInstance
  · rintro ⟨h, pos, F, _, h0, e⟩
    exact (h.isRenewal_of_points pos F h0 e).1

end Renewal
