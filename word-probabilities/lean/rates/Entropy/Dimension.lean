import Entropy.Main
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The one-sided process and its L^q-dimension in the prefix metric 2^(-first difference). -/
noncomputable section
namespace Entropy
open Finset Filter Topology MeasureTheory Flip
open Matrix hiding row
open Rate (Shift)

/-- The kernel fhat(i-j) on the natural numbers. -/
def Symbol.oneSided (s : Symbol 1) (i j : ℕ) : ℂ := s.coeff fun _ => (i : ℤ) - j

def line (i : ℕ) : Shift 1 := fun _ => i

lemma line_inj : Function.Injective line := fun a b h => by
  have := congrFun h 0
  simpa [line] using this

theorem Symbol.oneSided_contr (s : Symbol 1) (F : Finset ℕ) :
    Contr (of fun i j : F => s.oneSided i.1 j.1) := by
  let e : F → (F.map ⟨line, line_inj⟩ : Finset (Shift 1)) := F.equivMap ⟨line, line_inj⟩
  exact (s.contr (F.map ⟨line, line_inj⟩)).sub (e := e) (F.equivMap ⟨line, line_inj⟩).injective

/-- The one-sided process exists and is unique. -/
theorem Symbol.oneSided_process (s : Symbol 1) :
    ∃! μ : Measure (ℕ → Bool), IsDPP μ s.oneSided := exists_dpp _ s.oneSided_contr

def rangeCube (n : ℕ) : range n ≃ cube 1 n where
  toFun i := ⟨line i.1, Fintype.mem_piFinset.mpr fun _ => by
    have := mem_range.mp i.2
    simp only [line, Pi.zero_apply, mul_zero, zero_add, mem_Ico]
    omega⟩
  invFun x := ⟨(x.1 0).toNat, by
    have := mem_Ico.mp (Fintype.mem_piFinset.mp x.2 0)
    simp only [Pi.zero_apply, mul_zero, zero_add] at this
    exact mem_range.mpr (by omega)⟩
  left_inv i := by simp [line]
  right_inv x := by
    have := mem_Ico.mp (Fintype.mem_piFinset.mp x.2 0)
    simp only [Pi.zero_apply, mul_zero, zero_add] at this
    refine Subtype.ext (funext fun j => ?_)
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact Int.toNat_of_nonneg this.1

lemma prefix_ent (s : Symbol 1) {μ : Measure (ℕ → Bool)} (h : IsDPP μ s.oneSided)
    {G : Func} (g : Basic G) (n : ℕ) :
    G (range n) (word μ (range n)) = ent G s.coeff (cube 1 n) := by
  rw [h.word_eq]
  exact g.shift (rangeCube n) _ _ fun i j => rfl

/-- Integrating a power of the mass of the cylinder gives the power sum of the word law. -/
lemma cylinder_integral {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q)
    (n : ℕ) : ∫ x, μ.real (PiNat.cylinder x n) ^ (q - 1) ∂μ = Z q (word μ (range n)) := by
  have hm : Measurable ((range n).restrict (π := fun _ : ℕ => Bool)) :=
    Finset.measurable_restrict (X := fun _ : ℕ => Bool) (range n)
  have e (x : ℕ → Bool) : μ.real (PiNat.cylinder x n) =
      word μ (range n) ((range n).restrict (π := fun _ : ℕ => Bool) x) := by
    unfold word; congr 1; ext y
    simp only [PiNat.mem_cylinder_iff, Set.mem_setOf_eq, Finset.restrict]
    exact ⟨fun h i => h _ (mem_range.mp i.2), fun h i hi => h ⟨i, mem_range.mpr hi⟩⟩
  simp only [e]
  haveI : IsProbabilityMeasure (μ.map ((range n).restrict (π := fun _ : ℕ => Bool))) :=
    ⟨by rw [Measure.map_apply hm .univ]; simp⟩
  rw [← integral_map (φ := (range n).restrict (π := fun _ : ℕ => Bool)) hm.aemeasurable
    (f := fun w : range n → Bool => word μ (range n) w ^ (q - 1))
    (measurable_of_finite _).aestronglyMeasurable, integral_fintype (Integrable.of_finite)]
  refine sum_congr rfl fun w _ => ?_
  have m : (μ.map ((range n).restrict (π := fun _ : ℕ => Bool))).real {w} =
      word μ (range n) w := by
    rw [map_measureReal_apply hm (measurableSet_singleton w)]
    unfold word; congr 1; ext y
    simp [funext_iff]
  have nn : 0 ≤ word μ (range n) w := measureReal_nonneg
  rw [m, smul_eq_mul]
  rcases nn.eq_or_lt with z | z
  · rw [← z, zero_mul, Real.zero_rpow (by linarith)]
  · nth_rewrite 1 [← Real.rpow_one (word μ (range n) w)]
    rw [← Real.rpow_add z]; congr 1; ring

/-- Distance 2^(-first difference), zero on the diagonal. -/
def pdist (x y : ℕ → Bool) : ℝ := PiNat.dist.dist x y

private lemma far {m n : ℕ} (h : m < n) : 2 * (1/2 : ℝ) ^ n ≤ (1/2) ^ m := by
  have := pow_le_pow_of_le_one (a := (1/2:ℝ)) (by norm_num) (by norm_num) (Nat.succ_le_of_lt h)
  rw [pow_succ] at this
  linarith

lemma closed_ball (x : ℕ → Bool) {r : ℝ} {n : ℕ} (h1 : (1/2 : ℝ) ^ n ≤ r)
    (h2 : r < 2 * (1/2) ^ n) : {y | pdist x y ≤ r} = PiNat.cylinder x n := by
  ext y
  rw [Set.mem_setOf_eq, PiNat.mem_cylinder_comm, PiNat.mem_cylinder_iff_dist_le]
  refine ⟨fun h => ?_, fun h => le_trans h h1⟩
  by_cases e : x = y
  · subst e; rw [PiNat.dist_self]; positivity
  unfold pdist at h
  rw [PiNat.dist_eq_of_ne e] at h ⊢
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  by_contra! hc
  linarith [far hc]

lemma open_ball (x : ℕ → Bool) {r : ℝ} {n : ℕ} (h1 : (1/2 : ℝ) ^ n < r)
    (h2 : r ≤ 2 * (1/2) ^ n) : {y | pdist x y < r} = PiNat.cylinder x n := by
  ext y
  rw [Set.mem_setOf_eq, PiNat.mem_cylinder_comm, PiNat.mem_cylinder_iff_dist_le]
  refine ⟨fun h => ?_, fun h => lt_of_le_of_lt h h1⟩
  by_cases e : x = y
  · subst e; rw [PiNat.dist_self]; positivity
  unfold pdist at h
  rw [PiNat.dist_eq_of_ne e] at h ⊢
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  by_contra! hc
  linarith [far hc]

/-- Radii between consecutive powers of one half. -/
lemma radius_limit {a : ℕ → ℝ} {h : ℝ} (ha : Tendsto (fun n => a n / n) atTop (𝓝 h))
    (N : ℝ → ℕ) (hN : ∀ r : ℝ, 0 < r → r < 1 → (1/2 : ℝ) ^ N r ≤ r ∧ r ≤ 2 * (1/2) ^ N r) :
    Tendsto (fun r => a (N r) / -Real.log r) (𝓝[>] 0) (𝓝 (h / Real.log 2)) := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Tendsto (fun r => -Real.log r) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 := Ioo_mem_nhdsGT one_pos
  have b (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
      -Real.log r ≤ N r * Real.log 2 ∧ N r * Real.log 2 ≤ -Real.log r + Real.log 2 := by
    obtain ⟨p, q⟩ := hN r h0 h1
    have e : Real.log ((1/2 : ℝ) ^ N r) = -(N r * Real.log 2) := by
      rw [Real.log_pow, one_div, Real.log_inv]; ring
    have p' := Real.log_le_log (by positivity) p
    have q' := Real.log_le_log h0 q
    rw [Real.log_mul two_ne_zero (by positivity), e] at q'
    rw [e] at p'
    constructor <;> linarith
  have t1 : Tendsto (fun r => (N r : ℝ) * Real.log 2) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' _ (by filter_upwards [ev] with r hr using (b r hr.1 hr.2).1) hlog
  have t2 : Tendsto N (𝓝[>] 0) atTop := by
    have := t1.atTop_div_const l2
    simp only [mul_div_cancel_right₀ _ l2.ne'] at this
    exact tendsto_natCast_atTop_iff.mp this
  have t3 : Tendsto (fun r => (N r : ℝ) * Real.log 2 / -Real.log r) (𝓝[>] 0) (𝓝 1) := by
    have up : Tendsto (fun r => 1 + Real.log 2 / -Real.log r) (𝓝[>] 0) (𝓝 1) := by
      simpa using (hlog.const_div_atTop (Real.log 2)).const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
    · filter_upwards [ev] with r hr
      have pl : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr.1 hr.2)
      exact (one_le_div pl).mpr (b r hr.1 hr.2).1
    · filter_upwards [ev] with r hr
      have pl : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr.1 hr.2)
      rw [div_le_iff₀ pl, add_mul, one_mul, div_mul_cancel₀ _ pl.ne']
      exact (b r hr.1 hr.2).2
  have t4 := ((ha.comp t2).mul t3).div_const (Real.log 2)
  rw [mul_one] at t4
  refine t4.congr' ?_
  filter_upwards [ev, t2.eventually_ge_atTop 1] with r hr hn
  have hn' : (N r : ℝ) ≠ 0 := by positivity
  have pl : -Real.log r ≠ 0 := (neg_pos.mpr (Real.log_neg hr.1 hr.2)).ne'
  simp only [Function.comp_apply]
  field_simp

lemma log_ratio {z q : ℝ} (hq : 1 < q) (r : ℝ) :
    Real.log z / ((q - 1) * Real.log r) = Real.log z / (1 - q) / -Real.log r := by
  rw [div_div]; congr 1; ring

/-- **L^q-dimension.** For every measurable symbol on the circle and every real q > 1, the
    one-sided determinantal law has an L^q-dimension in the prefix metric, with closed or open
    balls. It is the entropy rate of order q divided by log 2. -/
theorem Symbol.dimension (s : Symbol 1) {μ : Measure (ℕ → Bool)} (hμ : IsDPP μ s.oneSided)
    {q : ℝ} (hq : 1 < q) : ∃ h : ℝ,
    (∀ F : ℕ → Finset (Shift 1), (∀ n, (F n).Nonempty) → IsFolner F →
      Tendsto (fun n => ent (ren q) s.coeff (F n) / #(F n)) atTop (𝓝 h)) ∧
    Tendsto (fun r => Real.log (∫ x, μ.real {y | pdist x y ≤ r} ^ (q - 1) ∂μ) /
      ((q - 1) * Real.log r)) (𝓝[>] 0) (𝓝 (h / Real.log 2)) ∧
    Tendsto (fun r => Real.log (∫ x, μ.real {y | pdist x y < r} ^ (q - 1) ∂μ) /
      ((q - 1) * Real.log r)) (𝓝[>] 0) (𝓝 (h / Real.log 2)) := by
  haveI := hμ.prob
  have g := ren_good (q := q) (by linarith) hq.ne'
  obtain ⟨h, hF, -⟩ := (limit g s.contr s.hasSum.summable).exists
  let a (n : ℕ) := H q (word μ (range n))
  have ha : Tendsto (fun n => a n / n) atTop (𝓝 h) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine (hF _ cube_nonempty cube_folner).congr fun n => ?_
    rw [← prefix_ent s hμ g.toBasic, cube, card_tile, pow_one]; rfl
  have near (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
      ∃ n : ℕ, (1/2 : ℝ) ^ n < r ∧ r ≤ 2 * (1/2) ^ n := by
    obtain ⟨n, p, q⟩ := exists_nat_pow_near_of_lt_one h0 h1.le (y := (1/2:ℝ))
      (by norm_num) (by norm_num)
    exact ⟨n + 1, p, by rw [pow_succ]; linarith⟩
  have near' (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
      ∃ n : ℕ, (1/2 : ℝ) ^ n ≤ r ∧ r < 2 * (1/2) ^ n := by
    obtain ⟨n, p, q⟩ := near r h0 h1
    rcases q.eq_or_lt with e | e
    · have hn : n ≠ 0 := by rintro rfl; norm_num at p; linarith
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have : r = (1/2) ^ m := by rw [e, pow_succ]; ring
      exact ⟨m, this.ge, by rw [this]; linarith [show (0:ℝ) < (1/2) ^ m by positivity]⟩
    · exact ⟨n, p.le, e⟩
  have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 := Ioo_mem_nhdsGT one_pos
  classical
  let N1 (r : ℝ) : ℕ := if w : 0 < r ∧ r < 1 then (near r w.1 w.2).choose else 0
  let N2 (r : ℝ) : ℕ := if w : 0 < r ∧ r < 1 then (near' r w.1 w.2).choose else 0
  have s1 (r : ℝ) (h0 : 0 < r) (h1 : r < 1) : (1/2 : ℝ) ^ N1 r < r ∧ r ≤ 2 * (1/2) ^ N1 r := by
    simp only [N1, dif_pos (show 0 < r ∧ r < 1 from ⟨h0, h1⟩)]
    exact (near r h0 h1).choose_spec
  have s2 (r : ℝ) (h0 : 0 < r) (h1 : r < 1) : (1/2 : ℝ) ^ N2 r ≤ r ∧ r < 2 * (1/2) ^ N2 r := by
    simp only [N2, dif_pos (show 0 < r ∧ r < 1 from ⟨h0, h1⟩)]
    exact (near' r h0 h1).choose_spec
  refine ⟨h, fun F ne fol => hF F ne fol.folner, ?_, ?_⟩
  · refine (radius_limit ha N2 fun r h0 h1 => ⟨(s2 r h0 h1).1, (s2 r h0 h1).2.le⟩).congr' ?_
    filter_upwards [ev] with r hr
    simp only [closed_ball _ (s2 r hr.1 hr.2).1 (s2 r hr.1 hr.2).2]
    rw [cylinder_integral hq, log_ratio hq]; rfl
  · refine (radius_limit ha N1 fun r h0 h1 => ⟨(s1 r h0 h1).1.le, (s1 r h0 h1).2⟩).congr' ?_
    filter_upwards [ev] with r hr
    simp only [open_ball _ (s1 r hr.1 hr.2).1 (s1 r hr.1 hr.2).2]
    rw [cylinder_integral hq, log_ratio hq]; rfl

end Entropy
#print axioms Entropy.Symbol.oneSided_process
#print axioms Entropy.Symbol.dimension
