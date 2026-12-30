import LongRunVariance.Fair
import LongRunVariance.Clip

open Filter Real Topology MeasureTheory ProbabilityTheory
namespace LongRunVariance

/-- It suffices to build one family of processes indexed by n. The even path
lengths in the manuscript can be indexed by their half-length. -/
def Examples (C : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → ∃ μ : Measure Path, IsProbabilityMeasure μ ∧
    Admissible μ (fun i x => x i) ∧ SignSymmetric μ ∧
    (∀ᵐ x ∂μ, x 0 ^ 2 ≤ C * n * log n ^ 4) ∧
    Var[fun x : Path => x 0; μ] ≤ C * n * log n ^ 3 ∧
    ∃ v, HasRate μ (fun i x => x i) v ∧ v ≤ C / n

theorem of_examples
    (lowerB : ∀ {B : ℝ}, 0 < B → ∀ {v : ℝ}, v ∈ rates B → 1 / (384 * B ^ 2) ≤ v)
    {C : ℝ} {N : ℕ} (hc : 1 ≤ C) (h : Examples C N) : MainStatement := by
  have hc' : 0 < C := by linarith
  have hlarge := (tendsto_pow_atTop (n := 2) (by decide : 2 ≠ 0) :
    Tendsto (fun x : ℝ => x ^ 2) atTop atTop).eventually (choose_scale 4 N hc)
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.1 (hlarge.and (eventually_ge_atTop (1:ℝ)))
  have hb : 0 < B₀ := lt_of_lt_of_le zero_lt_one (hB₀ B₀ le_rfl).2
  have aux (B : ℝ) (hB : B₀ ≤ B) :
      IsLeast (rates B) (m B) ∧ 1 / (384 * B ^ 2) ≤ m B ∧
      m B ≤ 32 * C ^ 2 * log B ^ 4 / B ^ 2 ∧
      ∃ μ : Measure Path, IsProbabilityMeasure μ ∧ Admissible μ (fun i x => x i) ∧
        SignSymmetric μ ∧ (∀ᵐ x ∂μ, |x 0| ≤ B) ∧
        ∃ v, HasRate μ (fun i x => x i) v ∧ v ≤ 32 * C ^ 2 * log B ^ 4 / B ^ 2 := by
    obtain ⟨⟨n,hn,_,hbd,hr⟩,h1⟩ := hB₀ B hB
    obtain ⟨μ,hμ,ha,hs,hx,_,v,hv,hu⟩ := h n hn
    have H : ∀ᵐ x ∂μ, |x 0| ≤ B := by
      filter_upwards [hx] with x hxx
      exact (sq_le_sq₀ (abs_nonneg _) (by linarith : 0 ≤ B)).mp
        (by rw [sq_abs]; exact hxx.trans hbd)
    have Hmin := minimum (B := B) (by linarith)
    have hv' : v ≤ 32 * C ^ 2 * log B ^ 4 / B ^ 2 := by
      refine hu.trans (hr.trans_eq ?_)
      rw [log_pow]; push_cast; ring
    exact ⟨Hmin,lowerB (hb.trans_le hB) Hmin.1,
      (Hmin.2 (show v ∈ rates B from ⟨μ,hμ,ha,H,hv⟩)).trans hv',μ,hμ,ha,hs,H,v,hv,hv'⟩
  refine ⟨⟨_,B₀,hb,aux⟩,exponent (C := 32*C^2) (by positivity) ?_,?_⟩
  · exact eventually_atTop.2 ⟨B₀,fun B hB => ⟨(aux B hB).2.1,(aux B hB).2.2.1⟩⟩
  · obtain ⟨V₀,hV⟩ := eventually_atTop.1 (choose_scale 3 N hc)
    refine ⟨2*C^2,max V₀ 1,by positivity,fun V hV' => ?_⟩
    obtain ⟨n,hn,_,hbd,hr⟩ := hV V ((le_max_left _ _).trans hV')
    obtain ⟨μ,hμ,ha,hs,hx,hvar,v,hv,hu⟩ := h n hn
    refine ⟨μ,hμ,ha,hs,⟨√(C * n * log n ^ 4),?_⟩,hvar.trans hbd,v,hv,hu.trans hr⟩
    filter_upwards [hx] with x hxx
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hxx

#print axioms of_examples

/-- Input needed from the unbounded path construction and the marginal tail
estimate. No joint tail estimate for adjacent sites is required. -/
def RawExamples (C : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → ∃ (μ : Measure Path) (B v : ℝ), IsProbabilityMeasure μ ∧
    Admissible μ (fun i x => x i) ∧ SignSymmetric μ ∧
    0 ≤ B ∧ (∃ k : ℤ, B = k + 1/2) ∧ B^2 ≤ C * n * log n ^ 4 ∧
    HasRate μ (fun i x => x i) v ∧ v ≤ C / n ∧
    Var[fun x : Path => x 0; μ] ≤ C * n * log n ^ 3 ∧
    Var[fun x : Path => x 0; μ] - Var[fun x : Path => x 0; μ.map (cut B)] ≤ C / n

lemma of_raw {C : ℝ} {N : ℕ} (hc : 1 ≤ C) (h : RawExamples C N) : Examples (2*C) N := by
  intro n hn
  obtain ⟨μ,B,v,hμ,ha,hs,hb,hl,hb2,hv,hv',hm,ht⟩ := h n hn
  haveI : IsProbabilityMeasure (μ.map (cut B)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_cut B).aemeasurable).mpr inferInstance
  have ha' := cut_admissible ha hs hb hl
  obtain ⟨u,hu,hu'⟩ := clipped_rate ha hs hb hl hv
  refine ⟨μ.map (cut B),inferInstance,ha',sym_cut hb hs,?_,?_,u,hu,?_⟩
  · filter_upwards [cut_bound (μ := μ) hb 0] with x hx
    rw [Real.norm_eq_abs] at hx
    have := sq_le_sq.mpr (hx.trans (le_abs_self B))
    linarith [sq_nonneg B]
  · have hh : Var[fun x : Path => x 0; μ.map (cut B)] ≤ Var[fun x : Path => x 0; μ] := by
      rw [ha'.variance_zero,ha.variance_zero,
        integral_map (measurable_cut B).aemeasurable (ha'.integrable_mul 0 0).aestronglyMeasurable]
      apply integral_mono ((ha'.integrable_mul 0 0).comp_measurable (measurable_cut B))
        (ha.integrable_mul 0 0)
      intro x
      change clip B 0 x * clip B 0 x ≤ x 0 * x 0
      have hh := pair_contraction hb (fun _ => x 0)
      change (clip B 0 x + clip B 0 x)^2 ≤ (x 0 + x 0)^2 at hh
      nlinarith
    linarith [variance_nonneg (fun x : Path => x 0) μ]
  · rw [mul_div_assoc]
    linarith

#print axioms of_raw
end LongRunVariance
