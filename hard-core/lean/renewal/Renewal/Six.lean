import Renewal.Returns

/-! # Gaps of length six and their neighbours

`skip X e` is the indicator of points at `e` and `e + 6` with none between them. Its products with
points outside `(e, e + 6)` have explicit integrals by two-dependence. Comparing a gap of length six
with its neighbouring gaps of length two then gives an inequality without runs of more than three
points. -/

open MeasureTheory ProbabilityTheory

namespace Renewal

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → Bool} {μ : Measure Ω}

/-- Indicator of points at `e` and `e + 6` with none between them. -/
noncomputable def skip (X : ℤ → Ω → Bool) (e : ℤ) (ω : Ω) : ℝ :=
  ind X {e, e + 6} ω - ind X {e, e + 2, e + 6} ω - ind X {e, e + 3, e + 6} ω -
    ind X {e, e + 4, e + 6} ω + ind X {e, e + 2, e + 4, e + 6} ω

namespace HardCore

lemma skip_nonneg (h : HardCore X μ) (e : ℤ) : ∀ᵐ ω ∂μ, 0 ≤ skip X e ω := by
  filter_upwards [h.exclusion (e + 2), h.exclusion (e + 3)] with ω h2 h3
  rw [show e + 2 + 1 = e + 3 by ring] at h2
  rw [show e + 3 + 1 = e + 4 by ring] at h3
  simp only [skip, ind, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  cases X e ω <;> cases X (e + 6) ω <;> cases x2 : X (e + 2) ω <;>
    cases x3 : X (e + 3) ω <;> cases x4 : X (e + 4) ω <;> simp_all

lemma integrable_skip (h : HardCore X μ) (S : Finset ℤ) (e : ℤ) :
    Integrable (fun ω => ind X S ω * skip X e ω) μ := by
  have i (S : Finset ℤ) := h.integrable_ind S
  have : Integrable (skip X e) μ := by
    change Integrable (fun ω => _) μ
    unfold skip
    fun_prop
  refine this.bdd_mul (c := 1) (i S).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ind_nonneg _ _)]
  exact ind_le_one _ _

/-- Probability of a gap of length six from `e` together with points at `T`, up to `e`, and at `R`,
from `e + 6` on. -/
lemma skip_mom (h : HardCore X μ) {e : ℤ} {T R : Finset ℤ} (hT : ∀ t ∈ T, t ≤ e)
    (hR : ∀ r ∈ R, e + 6 ≤ r) :
    ∫ ω, ind X (T ∪ R) ω * skip X e ω ∂μ =
      mom X μ (T ∪ {e}) * mom X μ ({e + 6} ∪ R) * (1 - runProb X μ 0) -
        mom X μ (T ∪ {e, e + 2}) * mom X μ ({e + 6} ∪ R) -
        mom X μ (T ∪ {e}) * mom X μ ({e + 4, e + 6} ∪ R) +
        mom X μ (T ∪ {e, e + 2, e + 4, e + 6} ∪ R) := by
  have i (S : Finset ℤ) := h.integrable_ind S
  have far {A B : Finset ℤ} (d : ∀ a ∈ A, ∀ b ∈ B, a + 3 ≤ b) :
      mom X μ (A ∪ B) = mom X μ A * mom X μ B :=
    h.mom_union fun a ha b hb => by have := d a ha b hb; rw [le_abs]; right; omega
  have one : mom X μ {e + 3} = runProb X μ 0 := by rw [← run_zero, h.mom_run]
  have s1 : T ∪ R ∪ {e, e + 6} = (T ∪ {e}) ∪ ({e + 6} ∪ R) := by ext x; simp; tauto
  have s2 : T ∪ R ∪ {e, e + 2, e + 6} = (T ∪ {e, e + 2}) ∪ ({e + 6} ∪ R) := by ext x; simp; tauto
  have s3 : T ∪ R ∪ {e, e + 3, e + 6} = (T ∪ {e}) ∪ {e + 3} ∪ ({e + 6} ∪ R) := by ext x; simp; tauto
  have s4 : T ∪ R ∪ {e, e + 4, e + 6} = (T ∪ {e}) ∪ ({e + 4, e + 6} ∪ R) := by ext x; simp; tauto
  have s5 : T ∪ R ∪ {e, e + 2, e + 4, e + 6} = T ∪ {e, e + 2, e + 4, e + 6} ∪ R := by
    ext x; simp
  have eq (ω : Ω) : ind X (T ∪ R) ω * skip X e ω =
      ind X ((T ∪ {e}) ∪ ({e + 6} ∪ R)) ω - ind X ((T ∪ {e, e + 2}) ∪ ({e + 6} ∪ R)) ω -
        ind X ((T ∪ {e}) ∪ {e + 3} ∪ ({e + 6} ∪ R)) ω -
        ind X ((T ∪ {e}) ∪ ({e + 4, e + 6} ∪ R)) ω +
        ind X (T ∪ {e, e + 2, e + 4, e + 6} ∪ R) ω := by
    rw [← s1, ← s2, ← s3, ← s4, ← s5]
    simp only [ind_union (T ∪ R), skip]
    ring
  simp only [eq]
  rw [integral_add (by fun_prop) (i _), integral_sub (by fun_prop) (i _),
    integral_sub (by fun_prop) (i _), integral_sub (i _) (i _)]
  simp only [h.integral_ind]
  have f1 : mom X μ ((T ∪ {e}) ∪ ({e + 6} ∪ R)) = mom X μ (T ∪ {e}) * mom X μ ({e + 6} ∪ R) :=
    far fun a ha b hb => by
      simp only [Finset.mem_union, Finset.mem_singleton] at ha hb
      have := hT a; have := hR b; grind
  have f2 : mom X μ ((T ∪ {e, e + 2}) ∪ ({e + 6} ∪ R)) =
      mom X μ (T ∪ {e, e + 2}) * mom X μ ({e + 6} ∪ R) :=
    far fun a ha b hb => by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha hb
      have := hT a; have := hR b; grind
  have f3 : mom X μ ((T ∪ {e}) ∪ {e + 3} ∪ ({e + 6} ∪ R)) =
      mom X μ (T ∪ {e}) * runProb X μ 0 * mom X μ ({e + 6} ∪ R) := by
    rw [far (A := T ∪ {e} ∪ {e + 3}), far (A := T ∪ {e}), one]
    all_goals
      intro a ha b hb
      simp only [Finset.mem_union, Finset.mem_singleton] at ha hb
      have := hT a; have := hR b; grind
  have f4 : mom X μ ((T ∪ {e}) ∪ ({e + 4, e + 6} ∪ R)) =
      mom X μ (T ∪ {e}) * mom X μ ({e + 4, e + 6} ∪ R) :=
    far fun a ha b hb => by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha hb
      have := hT a; have := hR b; grind
  rw [f1, f2, f3, f4]
  ring

/-- `k + 1` points at successive distances two, followed by a gap of length six. -/
lemma six_eq (h : HardCore X μ) (k : ℕ) :
    ∫ ω, ind X (run (-2 * k) k) ω * skip X 0 ω ∂μ =
      runProb X μ k * runProb X μ 0 * (1 - runProb X μ 0) - runProb X μ (k + 1) * runProb X μ 0 -
        runProb X μ k * runProb X μ 1 + runProb X μ (k + 3) := by
  have := h.skip_mom (e := 0) (T := run (-2 * k) k) (R := ∅)
    (fun t ht => by simp only [mem_run] at ht; omega) (by simp)
  have e1 : run (-2 * k) k ∪ {0} = run (-2 * k) k := by ext x; simp
  have e2 : run (-2 * k) k ∪ {0, 0 + 2} = run (-2 * k) (k + 1) := by ext x; simp; omega
  have e3 : ({0 + 6} : Finset ℤ) = run 6 0 := by ext x; simp; omega
  have e4 : ({0 + 4, 0 + 6} : Finset ℤ) = run 4 1 := by ext x; simp; omega
  have e5 : run (-2 * k) k ∪ {0, 0 + 2, 0 + 4, 0 + 6} = run (-2 * k) (k + 3) := by
    ext x; simp; omega
  rw [Finset.union_empty, Finset.union_empty, Finset.union_empty, Finset.union_empty,
    e5, e4, e2, e1, e3] at this
  simpa only [h.mom_run] using this

/-- Gaps of length six from the end of a run. The left side is the probability of the event with a run
of `k + 1` points, the right side bounds it by the case of one point. -/
lemma six (h : HardCore X μ) (k : ℕ) :
    0 ≤ runProb X μ k * runProb X μ 0 - runProb X μ (k + 1) * runProb X μ 0 -
      runProb X μ k * runProb X μ 0 ^ 2 - runProb X μ k * runProb X μ 1 + runProb X μ (k + 3) ∧
    runProb X μ k * runProb X μ 0 - runProb X μ (k + 1) * runProb X μ 0 -
      runProb X μ k * runProb X μ 0 ^ 2 - runProb X μ k * runProb X μ 1 + runProb X μ (k + 3) ≤
    runProb X μ 0 ^ 2 - 2 * runProb X μ 0 * runProb X μ 1 - runProb X μ 0 ^ 3 + runProb X μ 3 := by
  have a := h.six_eq k
  have b := h.six_eq 0
  have lo : 0 ≤ ∫ ω, ind X (run (-2 * k) k) ω * skip X 0 ω ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [h.skip_nonneg 0] with ω hω
    exact mul_nonneg (ind_nonneg _ _) hω
  have up : ∫ ω, ind X (run (-2 * k) k) ω * skip X 0 ω ∂μ ≤
      ∫ ω, ind X (run (-2 * (0 : ℕ)) 0) ω * skip X 0 ω ∂μ := by
    refine integral_mono_ae (h.integrable_skip _ _) (h.integrable_skip _ _) ?_
    filter_upwards [h.skip_nonneg 0] with ω hω
    refine mul_le_mul_of_nonneg_right ?_ hω
    have sub : run (-2 * k) k = run (-2 * (0 : ℕ)) 0 ∪ run (-2 * k) k := by ext x; simp; omega
    rw [sub, ind_union]
    exact mul_le_of_le_one_right (ind_nonneg _ _) (ind_le_one _ _)
  constructor <;> linarith

/-- A gap of length six with gaps of length two on both sides is at most as likely as with one on the
left. If the gap of length six is not preceded by a gap of length two, or is preceded by two of them,
then no more than one of the sites three and four steps back can be a point. -/
lemma six_neighbours (h : HardCore X μ) :
    (3 * runProb X μ 0 - 1) *
        (runProb X μ 0 ^ 2 - 2 * runProb X μ 0 * runProb X μ 1 - runProb X μ 0 ^ 3 + runProb X μ 3) ≤
      runProb X μ 0 ^ 3 - 2 * runProb X μ 0 ^ 2 * runProb X μ 1 - runProb X μ 0 ^ 4 -
        (1 - runProb X μ 0) * runProb X μ 1 ^ 2 +
        runProb X μ 2 * (runProb X μ 0 - runProb X μ 0 ^ 2 + runProb X μ 1) := by
  have one (s : ℤ) (hs : s = -3 ∨ s = -4) : ∫ ω, ind X {s} ω * skip X 0 ω ∂μ =
      runProb X μ 0 * (runProb X μ 0 ^ 2 - 2 * runProb X μ 0 * runProb X μ 1 - runProb X μ 0 ^ 3 +
        runProb X μ 3) := by
    have := h.skip_mom (e := 0) (T := {s}) (R := ∅) (by simp; omega) (by simp)
    have e1 : ({s} ∪ {0} : Finset ℤ) = run s 0 ∪ run 0 0 := by ext x; simp; omega
    have e2 : ({s} ∪ {0, 0 + 2} : Finset ℤ) = run s 0 ∪ run 0 1 := by ext x; simp; omega
    have e3 : ({0 + 6} : Finset ℤ) = run 6 0 := by ext x; simp; omega
    have e4 : ({0 + 4, 0 + 6} : Finset ℤ) = run 4 1 := by ext x; simp; omega
    have e5 : ({s} ∪ {0, 0 + 2, 0 + 4, 0 + 6} : Finset ℤ) = run s 0 ∪ run 0 3 := by
      ext x; simp; omega
    rw [Finset.union_empty, Finset.union_empty, Finset.union_empty, Finset.union_empty,
      e5, e4, e2, e1, e3, h.mom_two 0 0 (by push_cast; omega), h.mom_two 0 1 (by push_cast; omega),
      h.mom_two 0 3 (by push_cast; omega), h.mom_run, h.mom_run] at this
    rw [this]; ring
  have both : ∫ ω, ind X ({-2} ∪ {8}) ω * skip X 0 ω ∂μ =
      runProb X μ 1 ^ 2 * (1 - runProb X μ 0) - 2 * runProb X μ 1 * runProb X μ 2 +
        runProb X μ 5 := by
    have := h.skip_mom (e := 0) (T := {-2}) (R := {8}) (by simp) (by simp)
    have e1 : ({-2} ∪ {0} : Finset ℤ) = run (-2) 1 := by ext x; simp; omega
    have e2 : ({-2} ∪ {0, 0 + 2} : Finset ℤ) = run (-2) 2 := by ext x; simp; omega
    have e3 : ({0 + 6} ∪ {8} : Finset ℤ) = run 6 1 := by ext x; simp; omega
    have e4 : ({0 + 4, 0 + 6} ∪ {8} : Finset ℤ) = run 4 2 := by ext x; simp; omega
    have e5 : ({-2} ∪ {0, 0 + 2, 0 + 4, 0 + 6} ∪ {8} : Finset ℤ) = run (-2) 5 := by
      ext x; simp; omega
    rw [e5, e4, e2, e1, e3, h.mom_run, h.mom_run, h.mom_run, h.mom_run, h.mom_run] at this
    rw [this]; ring
  have a0 := h.six_eq 0
  have a1 := h.six_eq 1
  have a2 := h.six_eq 2
  have r0 : run (-2 * (0 : ℕ)) 0 = {0} := by ext x; simp; omega
  have r1 : run (-2 * (1 : ℕ)) 1 = {-2, 0} := by ext x; simp; omega
  have r2 : run (-2 * (2 : ℕ)) 2 = {-4, -2, 0} := by ext x; simp; omega
  rw [r0] at a0
  rw [r1] at a1
  rw [r2] at a2
  have i (S : Finset ℤ) := h.integrable_skip S 0
  have right : ∫ ω, ind X ({-2} ∪ {8}) ω * skip X 0 ω ∂μ ≤ ∫ ω, ind X {-2, 0} ω * skip X 0 ω ∂μ := by
    refine integral_mono_ae (i _) (i _) ?_
    filter_upwards [h.skip_nonneg 0] with ω hω
    have : ind X ({-2} ∪ {8}) ω * skip X 0 ω = ind X {8} ω * (ind X {-2, 0} ω * skip X 0 ω) := by
      simp only [skip, ind, Finset.mem_union, Finset.forall_mem_insert, Finset.mem_singleton,
        forall_eq, forall_eq_or_imp]
      cases X 0 ω <;> cases X (-2) ω <;> cases X 8 ω <;> simp
    rw [this]
    exact mul_le_of_le_one_left (mul_nonneg (ind_nonneg _ _) hω) (ind_le_one _ _)
  have left : 0 ≤ ∫ ω, (ind X {0} ω * skip X 0 ω - ind X {-2, 0} ω * skip X 0 ω -
      ind X {-3} ω * skip X 0 ω - ind X {-4} ω * skip X 0 ω +
      ind X {-4, -2, 0} ω * skip X 0 ω) ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [h.skip_nonneg 0, h.exclusion (-4), h.exclusion (-3)] with ω hω h4 h3
    norm_num at h4 h3
    have : ind X {0} ω * skip X 0 ω - ind X {-2, 0} ω * skip X 0 ω -
        ind X {-3} ω * skip X 0 ω - ind X {-4} ω * skip X 0 ω + ind X {-4, -2, 0} ω * skip X 0 ω =
        (ind X {0} ω - ind X {-2, 0} ω - ind X {-3} ω - ind X {-4} ω + ind X {-4, -2, 0} ω) *
          skip X 0 ω := by ring
    rw [Pi.zero_apply, this]
    by_cases x0 : X 0 ω = true
    · refine mul_nonneg ?_ hω
      simp only [ind, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
      cases x2 : X (-2) ω <;> cases x3 : X (-3) ω <;> cases x4 : X (-4) ω <;> simp_all
    · have : skip X 0 ω = 0 := by simp [skip, ind, x0]
      rw [this, mul_zero]
  rw [integral_add (by fun_prop) (i _), integral_sub (by fun_prop) (i _),
    integral_sub (by fun_prop) (i _), integral_sub (i _) (i _), one _ (.inl rfl), one _ (.inr rfl),
    a0, a1, a2] at left
  rw [both, a1] at right
  norm_num at left right
  linarith

end HardCore
end Renewal
