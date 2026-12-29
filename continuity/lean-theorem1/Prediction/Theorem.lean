-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction.Bounds

/-! # Theorem 1 of "When is determinantal prediction continuous?"

All definitions are in `Prediction.Statement`. Throughout, s is a measurable symbol f on the torus
(ℝ/ℤ)^d with values in [0,1], not almost everywhere 0 or 1, and μ is a probability measure on
{0,1}^(ℤ^d) whose inclusion probabilities are the principal minors of [f̂(i - j)].
`Symbol.exists_unique` provides exactly one such μ for each f. -/
noncomputable section
namespace Prediction
open MeasureTheory Filter Topology

variable {d : ℕ}

/-- The prediction given the sigma-algebra of all other sites. -/
def cexp (μ : Measure (Site d → Bool)) : (Site d → Bool) → ℝ :=
  μ[bit | MeasurableSpace.comap others inferInstance]

/-- If the site 0 is almost surely not c outside an event of the other sites, then the conditional
    probability of c vanishes there. This is `support_transfer` in `AlmostEndpoints.lean`. -/
lemma transfer {μ : Measure (Site d → Bool)} [IsProbabilityMeasure μ] {P : Set (Obs d)}
    (hP : MeasurableSet P) {t b : (Site d → Bool) → ℝ} (ht : Integrable t μ) (nn : 0 ≤ᵐ[μ] t)
    (cal : ∫ ω in others ⁻¹' Pᶜ, t ω ∂μ = ∫ ω in others ⁻¹' Pᶜ, b ω ∂μ)
    (piv : ∀ᵐ ω ∂μ, others ω ∉ P → b ω = 0) : ∀ᵐ ω ∂μ, 0 < t ω → others ω ∈ P := by
  have m : MeasurableSet (others ⁻¹' Pᶜ : Set (Site d → Bool)) := others_meas hP.compl
  have hb : b =ᵐ[μ.restrict (others ⁻¹' Pᶜ)] 0 := (ae_restrict_iff' m).mpr piv
  have z : t =ᵐ[μ.restrict (others ⁻¹' Pᶜ)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae nn) ht.integrableOn).mp
      (cal.trans ((integral_congr_ae hb).trans (integral_zero _ _)))
  filter_upwards [(ae_restrict_iff' m).mp z] with ω hω pos
  by_contra q
  exact pos.ne' (hω q)

/-- Under the integrability condition the two bounds agree with the prediction almost surely, and the
    prediction lies strictly between 0 and 1. -/
theorem ae_agree {s : Symbol d} (h0 : ¬ s.f =ᵐ[volume] 0) (h1 : ¬ s.f =ᵐ[volume] 1)
    {μ : Measure (Site d → Bool)} (hμ : IsDPP μ s.kernel) (hi : Integrability s) :
    ∀ᵐ ω ∂μ, lo s (others ω) = cexp μ ω ∧ cexp μ ω = 1 - lo s.dual (swap (others ω)) ∧
      0 < cexp μ ω ∧ cexp μ ω < 1 := by
  have := hμ.prob
  have h := s.strict hμ h0 h1
  have h' := Symbol.strict_swap hμ h0 h1
  obtain ⟨hp, hp'⟩ := integrability_iff.mp hi
  have hr := hp.range hp'
  have hm : MeasurableSpace.comap others inferInstance ≤
      (inferInstance : MeasurableSpace (Site d → Bool)) := others_meas.comap_le
  have ti : Integrable (cexp μ) μ := integrable_condExp
  -- the prediction lies between the bounds
  have bet : ∀ᵐ ω ∂μ, lo s (others ω) ≤ cexp μ ω ∧ cexp μ ω ≤ 1 - lo s.dual (swap (others ω)) := by
    filter_upwards [levy h] with ω hω
    exact lim_between h h' hr hω
  have good := ae_good hμ hi
  -- the two events
  let P : Set (Obs d) := {y | ∃ w, s.Adm y w}
  let N : Set (Obs d) := {y | ∃ w, s.dual.Adm (swap y) w}
  have mP : MeasurableSet P := adm_meas
  have mN : MeasurableSet N := meas_swap adm_meas
  have cal (A : Set (Obs d)) (hA : MeasurableSet A) :
      ∫ ω in others ⁻¹' A, cexp μ ω ∂μ = ∫ ω in others ⁻¹' A, bit ω ∂μ :=
    setIntegral_condExp hm bit_int ⟨A, hA, rfl⟩
  have inP : ∀ᵐ ω ∂μ, 0 < 1 - cexp μ ω → others ω ∈ P := by
    refine transfer mP ((integrable_const 1).sub ti) ?_ (b := fun ω => 1 - bit ω) ?_ ?_
    · filter_upwards [bet] with ω b
      change 0 ≤ 1 - cexp μ ω
      linarith [b.2, lo_nonneg (s := s.dual) (swap (others ω))]
    · rw [integral_sub (integrable_const _) ti.integrableOn,
        integral_sub (integrable_const _) bit_int.integrableOn, cal _ mP.compl]
    · filter_upwards [good] with ω g q
      cases e : ω 0
      · exfalso
        obtain ⟨w, c, hw, hc, c0⟩ := g.zero 0 e
        exact q ⟨w, c, hw, c0, fun k hk => hc k.1 hk⟩
      · simp [bit, e]
  have inN : ∀ᵐ ω ∂μ, 0 < cexp μ ω → others ω ∈ N := by
    refine transfer mN ti ?_ (cal _ mN.compl) ?_
    · filter_upwards [bet] with ω b
      exact (lo_nonneg _).trans b.1
    · filter_upwards [good] with ω g q
      cases e : ω 0
      · simp [bit, e]
      · exfalso
        obtain ⟨w, c, hw, hc, c0⟩ := g.one 0 e
        exact q ⟨w, c, hw, c0, fun k hk => hc k.1 hk⟩
  filter_upwards [bet, good, inP, inN] with ω b g a a'
  have pos (q : others ω ∈ P) : 0 < cexp μ ω := by
    obtain ⟨w, hw⟩ := q
    exact (ratio_pos w).trans_le ((le_lo hw).trans b.1)
  have lt (q : others ω ∈ N) : cexp μ ω < 1 := by
    obtain ⟨w, hw⟩ := q
    linarith [b.2, (ratio_pos w).trans_le (le_lo hw)]
  have p : others ω ∈ P := by
    refine a ?_
    rcases lt_or_ge (cexp μ ω) 1 with q | q
    · linarith
    · linarith [lt (a' (by linarith))]
  have n := a' (pos p)
  obtain ⟨w, hw⟩ := p
  obtain ⟨v, hv⟩ := n
  have e := g.agree hr hw hv
  exact ⟨le_antisymm b.1 (b.2.trans e), le_antisymm b.2 (e.trans b.1), pos ⟨w, hw⟩, lt ⟨v, hv⟩⟩

/-- **Sufficiency.** Under the integrability condition some version of the prediction is continuous at
    almost every observation. -/
theorem sufficiency {s : Symbol d} (h0 : ¬ s.f =ᵐ[volume] 0) (h1 : ¬ s.f =ᵐ[volume] 1)
    {μ : Measure (Site d → Bool)} (hμ : IsDPP μ s.kernel) (hi : Integrability s) :
    ∃ G, IsVersion μ G ∧ ∀ᵐ y ∂(μ.map others), ContinuousAt G y := by
  have := hμ.prob
  have h := s.strict hμ h0 h1
  have h' := Symbol.strict_swap hμ h0 h1
  obtain ⟨hp, hp'⟩ := integrability_iff.mp hi
  have a := ae_agree h0 h1 hμ hi
  refine ⟨lo s, ⟨lo_meas, a.mono fun ω b => b.1⟩, ?_⟩
  refine (ae_map_iff others_meas.aemeasurable (measurableSet_of_continuousAt _)).mpr ?_
  filter_upwards [a] with ω b
  exact lo_continuousAt h h' (hp.range hp') (b.1.trans b.2.1)

/-- **Theorem 1.** Let f be a measurable function on the torus (ℝ/ℤ)^d with values in [0,1], not almost
    everywhere 0 and not almost everywhere 1, and let X be the stationary determinantal process with
    symbol f. The conditional probability of X₀ = 1 given all other sites has a version that is
    continuous at almost every observation if and only if |h|²/(f(1-f)) is integrable for some nonzero
    trigonometric polynomial h. In this case every version lies strictly between 0 and 1 almost
    surely. -/
theorem prediction (s : Symbol d) (h0 : ¬ s.f =ᵐ[volume] 0) (h1 : ¬ s.f =ᵐ[volume] 1)
    {μ : Measure (Site d → Bool)} (hμ : IsDPP μ s.kernel) :
    ((∃ G, IsVersion μ G ∧ ∀ᵐ y ∂(μ.map others), ContinuousAt G y) ↔ Integrability s) ∧
    (Integrability s → ∀ G, IsVersion μ G → ∀ᵐ y ∂(μ.map others), 0 < G y ∧ G y < 1) := by
  refine ⟨⟨necessity h0 h1 hμ, sufficiency h0 h1 hμ⟩, fun hi G hG => ?_⟩
  have m : MeasurableSet {y | 0 < G y ∧ G y < 1} :=
    hG.meas measurableSet_Ioo
  refine (ae_map_iff others_meas.aemeasurable m).mpr ?_
  filter_upwards [ae_agree h0 h1 hμ hi, hG.ae_eq] with ω a b
  rw [b]
  exact a.2.2

/-- The claim of `Prediction.Statement`. -/
theorem theorem1 : Theorem1 := fun _ s h0 h1 _ hμ => prediction s h0 h1 hμ

/-- The remark after Theorem 1. If f is a trigonometric polynomial, not almost everywhere 0 or 1, then
    the integrability condition holds with h = f(1-f), so some version of the prediction is continuous
    at almost every observation, in every dimension. -/
theorem finite_range (s : Symbol d) (h0 : ¬ s.f =ᵐ[volume] 0) (h1 : ¬ s.f =ᵐ[volume] 1)
    {c : Site d →₀ ℂ} (hc : ∀ᵐ t, trig c t = s.f t) {μ : Measure (Site d → Bool)}
    (hμ : IsDPP μ s.kernel) :
    Integrability s ∧ ∃ G, IsVersion μ G ∧ ∀ᵐ y ∂(μ.map others), ContinuousAt G y := by
  have hi : Integrability s := by
    let e : Site d →₀ ℂ := Finsupp.single 0 1 - c
    have he (t : Torus d) : trig e t = 1 - trig c t := by
      rw [trig_sub, trig_single, UnitAddTorus.mFourier_zero]; simp
    have c0 : c ≠ 0 := fun q => h0 (by
      filter_upwards [hc] with t p
      rw [q, trig_zero] at p
      exact_mod_cast p.symm)
    have e0 : e ≠ 0 := fun q => h1 (by
      filter_upwards [hc] with t p
      have := he t
      rw [q, trig_zero, p] at this
      have : (1 - s.f t : ℝ) = 0 := by exact_mod_cast this.symm
      change s.f t = 1
      linarith)
    refine ⟨conv c e, fun q => ?_, ?_⟩
    · have : ∀ᵐ _ : Torus d, False := by
        filter_upwards [trig_ne c0, trig_ne e0] with t a b
        have := trig_conv c e t
        rw [q, trig_zero] at this
        exact mul_ne_zero a b this.symm
      exact this.exists.choose_spec
    · refine (lintegral_mono_ae (g := fun _ => 1) ?_).trans_lt (by simp)
      filter_upwards [hc] with t p
      have x0 : 0 ≤ s.f t * (1 - s.f t) := mul_nonneg (s.nonneg t) (sub_nonneg.mpr (s.le_one t))
      have n : ‖trig (conv c e) t‖ = s.f t * (1 - s.f t) := by
        rw [trig_conv, he, p, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
          Complex.norm_real, Real.norm_of_nonneg x0]
      rw [n, sq, ENNReal.ofReal_mul x0, mul_div_assoc]
      refine (mul_le_of_le_one_right' ENNReal.div_self_le_one).trans (ENNReal.ofReal_le_one.mpr ?_)
      nlinarith [s.nonneg t, s.le_one t]
  exact ⟨hi, sufficiency h0 h1 hμ hi⟩

end Prediction
