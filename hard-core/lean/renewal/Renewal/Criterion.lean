import Renewal.Extension
import Renewal.Runs

/-! # The criterion of Section 2

A renewal with density `p` and conditional probability `a` of a point at two exists exactly when all
first-return coefficients `gap a p n` are nonnegative. They are then the probabilities of its gaps, and
the law of the process is determined by `a` and `p`. -/

open MeasureTheory ProbabilityTheory

namespace Renewal

/-- The moment weights in the form of equation (1) of the paper. -/
lemma moment_eq_pow {a p : ℝ} (hp : p ≠ 0) {S : Finset ℤ} (hS : ∀ i ∈ S, i + 1 ∉ S) :
    moment a p S = p ^ S.card * (a / p) ^ (S.filter fun i => i + 2 ∈ S).card := by
  have e : ∀ i ∈ S, factor a p S i = p * if i + 2 ∈ S then a / p else 1 := fun i hi => by
    rw [factor, ite_eq_right (hS i hi)]
    split
    · field_simp
    · rw [mul_one]
  rw [moment, Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_const,
    ← Finset.prod_filter, Finset.prod_const]

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → Bool} {μ : Measure Ω}

/-- Conditional probabilities of single sites given a point at the origin. -/
lemma HardCore.pair (h : HardCore X μ) (pos : 0 < density X μ) (n : ℕ) :
    (palm X μ).real {ω | X n ω = true} =
      pairProb (runProb X μ 1 / runProb X μ 0) (runProb X μ 0) n := by
  have m0 : MeasurableSet {ω | X 0 ω = true} := h.measurable 0 (measurableSet_singleton true)
  have p0 : runProb X μ 0 ≠ 0 := by rw [← density_eq]; exact pos.ne'
  have e : (palm X μ).real {ω | X n ω = true} = mom X μ {0, (n : ℤ)} / runProb X μ 0 := by
    rw [← density_eq, palm, Measure.real, cond_apply m0, ENNReal.toReal_mul, ENNReal.toReal_inv,
      mom, density, Measure.real, Measure.real, inv_mul_eq_div]
    congr 3
    ext ω; simp
  rw [e]
  match n with
  | 0 =>
    have : ({0, ((0 : ℕ) : ℤ)} : Finset ℤ) = run 0 0 := by ext x; simp; omega
    rw [this]; exact div_self p0
  | 1 =>
    rw [h.mom_adjacent (i := 0) (by simp) (by simp)]; simp [pairProb]
  | 2 =>
    have : ({0, ((2 : ℕ) : ℤ)} : Finset ℤ) = run 0 1 := by ext x; simp; omega
    rw [this]; rfl
  | m + 3 =>
    have : ({0, ((m + 3 : ℕ) : ℤ)} : Finset ℤ) = run 0 0 ∪ run (m + 3) 0 := by
      ext x; simp; omega
    rw [this, h.mom_two 0 0 (by push_cast; omega), mul_div_cancel_right₀ _ p0]; rfl

namespace IsRenewal

/-- Necessity in the criterion. The gaps of a renewal have the first-return coefficients as their
probabilities. -/
theorem gap_prob (h : IsRenewal X μ) (n : ℕ) :
    (palm X μ).real {ω | spacing X 0 ω = n} =
      gap (runProb X μ 1 / runProb X μ 0) (runProb X μ 0) n := by
  have pos := h.positive
  have ms := measurable_spacing h.measurable
  have := h.palm_probability pos
  set a := runProb X μ 1 / runProb X μ 0
  set p := runProb X μ 0
  let F := (palm X μ).map (spacing X 0)
  have pF : IsProbabilityMeasure F :=
    (Measure.isProbabilityMeasure_map_iff (ms 0).aemeasurable).mpr inferInstance
  have fib (n : ℕ) : F.real {n} = (palm X μ).real {ω | spacing X 0 ω = n} := by
    rw [Measure.real, Measure.map_apply (ms 0) (measurableSet_singleton n)]; rfl
  obtain ⟨zero, law⟩ := h.points
  have hits (n : ℕ) : (hit F n).toReal = pairProb a p n := by
    rw [← h.pair pos n]
    have mr : MeasurableSet {y : ℕ → Bool | y n = true} :=
      (show Measurable fun y : ℕ → Bool => y n from measurable_pi_apply n) (measurableSet_singleton true)
    have e : hit F n = palm X μ (right X ⁻¹' {y | y n = true}) := by
      rw [← Measure.map_apply h.measurable_right mr, law, Measure.map_apply measurable_points mr]
      rfl
    rw [e]
    rfl
  rw [← fib]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Measure.real, zero]; simp [gap]
    · have s := congrArg ENNReal.toReal (hit_step F hn)
      have fin : ∀ k ∈ Finset.range (n + 1), F {k} * hit F (n - k) ≠ ⊤ := fun k _ =>
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
      rw [ENNReal.toReal_sum fin] at s
      simp only [ENNReal.toReal_mul, hits] at s
      rw [← renewal_equation a p hn, Finset.sum_range_succ, Finset.sum_range_succ] at s
      have t : ∑ k ∈ Finset.range n, (F {k}).toReal * pairProb a p (n - k) =
          ∑ k ∈ Finset.range n, gap a p k * pairProb a p (n - k) :=
        Finset.sum_congr rfl fun k hk => by
          rw [← ih k (Finset.mem_range.mp hk)]; rfl
      rw [t] at s
      simp only [Nat.sub_self, pairProb, mul_one] at s
      exact (add_left_cancel s).symm

/-- The parameters of a renewal are feasible. -/
theorem feasible (h : IsRenewal X μ) : Feasible (runProb X μ 1 / runProb X μ 0) (runProb X μ 0) where
  pos := by rw [← density_eq]; exact h.positive
  nonneg n := h.gap_prob n ▸ measureReal_nonneg

/-- All moments of a renewal, from its density and the conditional probability of a point at two. -/
theorem moments (h : IsRenewal X μ) (S : Finset ℤ) :
    mom X μ S = moment (runProb X μ 1 / runProb X μ 0) (runProb X μ 0) S := by
  have p0 : runProb X μ 0 ≠ 0 := by rw [← density_eq]; exact h.positive.ne'
  refine h.mom_eq (fun k => ?_) S
  change runProb X μ k = _
  have e := h.runProb_eq 1
  rw [pow_one] at e
  rw [h.runProb_eq k, e, mul_div_cancel_left₀ _ p0]

/-- The parameters determine the law. -/
theorem law_unique {Ω' : Type*} [MeasurableSpace Ω'] {Y : ℤ → Ω' → Bool} {ν : Measure Ω'}
    (h : IsRenewal X μ) (h' : IsRenewal Y ν) (e0 : density X μ = density Y ν)
    (e2 : (palm X μ).real {ω | X 2 ω = true} = (palm Y ν).real {ω | Y 2 ω = true}) :
    μ.map (fun ω i => X i ω) = ν.map (fun ω i => Y i ω) := by
  have a := h.pair h.positive 2
  have b := h'.pair h'.positive 2
  simp only [pairProb, Nat.cast_ofNat] at a b
  refine Renewal.law_unique h.toHardCore h'.toHardCore fun S => ?_
  rw [h.moments, h'.moments, ← a, ← b, e2, ← density_eq, ← density_eq, e0]

end IsRenewal

/-- **Criterion of Section 2, as an equivalence.** For `p > 0` there is a renewal with density `p` and
conditional probability `a` of a point at two exactly when all first-return coefficients are
nonnegative. Its law is then unique and its gaps have the probabilities `gap a p n`. -/
theorem renewal_iff {a p : ℝ} (hp : 0 < p) :
    (∃ ν : Measure (ℤ → Bool), IsRenewal coord ν ∧ density coord ν = p ∧
      (palm coord ν).real {x | x 2 = true} = a) ↔ ∀ n, 0 ≤ gap a p n := by
  constructor
  · rintro ⟨ν, h, rfl, rfl⟩ n
    have a := h.pair h.positive 2
    simp only [pairProb, Nat.cast_ofNat, coord] at a
    have := h.feasible.nonneg n
    rwa [← a, ← density_eq] at this
  · intro f
    have h : Feasible a p := ⟨hp, f⟩
    obtain ⟨ν, hν, m⟩ := h.exists_law
    obtain ⟨ren, dens, -⟩ := h.isRenewal m
    refine ⟨ν, ren, dens, ?_⟩
    have b := ren.pair ren.positive 2
    simp only [pairProb, Nat.cast_ofNat, coord] at b
    have r1 : runProb coord ν 1 = p * a := by
      have : ν (ones (run 0 1)) = ENNReal.ofReal (p * a ^ 1) := by rw [m, moment_run]
      rw [runProb, mom, Measure.real]
      change (ν (ones (run 0 1))).toReal = _
      rw [this, ENNReal.toReal_ofReal (mul_nonneg hp.le (pow_nonneg h.a_nonneg 1)), pow_one]
    rw [b, r1, ← density_eq, dens, mul_div_cancel_left₀ _ hp.ne']

/-- The reduction from renewals to the algebraic domain `Allowed` over which `optimum` is stated. -/
theorem IsRenewal.allowed (h : IsRenewal X μ) :
    Allowed (runProb X μ 1 / runProb X μ 0) (runProb X μ 0) := by
  have pos : 0 < runProb X μ 0 := h.feasible.pos
  refine ⟨nonneg_of_mul_nonneg_right (a := runProb X μ 0) ?_ pos, fun n _ => h.feasible.nonneg n⟩
  have v := h.variance
  have e : runProb X μ 0 * (1 + 2 * (runProb X μ 1 / runProb X μ 0) - 5 * runProb X μ 0) =
      runProb X μ 0 + 2 * runProb X μ 1 - 5 * runProb X μ 0 ^ 2 := by field_simp
  rwa [e]

/-- `Allowed` describes exactly the parameters of renewals. -/
theorem allowed_iff {a p : ℝ} (hp : 0 < p) :
    (∃ ν : Measure (ℤ → Bool), IsRenewal coord ν ∧ density coord ν = p ∧
      (palm coord ν).real {x | x 2 = true} = a) ↔ Allowed a p := by
  constructor
  · rintro ⟨ν, h, rfl, rfl⟩
    have a := h.pair h.positive 2
    simp only [pairProb, Nat.cast_ofNat, coord] at a
    have := h.allowed
    rwa [← a, ← density_eq] at this
  · refine fun h => (renewal_iff hp).mpr fun n => ?_
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp [gap]
    · exact h.2 n hn

end Renewal
