-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Past.Rate

/-! # Theorem 1 of "The remote past of a stationary determinantal process"

All definitions are in `Past.Definitions`. Throughout, s is a measurable symbol f on the circle with
values in [0,1], not almost everywhere 0 or 1, and μ is a probability measure on {0,1}^ℤ whose
inclusion probabilities are the principal minors of [f̂(i - j)]. `Symbol.exists_unique` provides
exactly one such μ for each f. -/
noncomputable section
namespace Past
open MeasureTheory Filter Topology
open AddCircle (haarAddCircle)

variable (s : Symbol) (h0 : ¬ s.f =ᵐ[haarAddCircle] 0) (h1 : ¬ s.f =ᵐ[haarAddCircle] 1)
  {μ : Measure (ℤ → Bool)} (hμ : IsDPP μ s.kernel)
include h0 h1 hμ

/-- **Theorem 1.** Put a = GM(f) and b = GM(1 - f).

    The conditional probability of X₀ = 1 given the strict past has a version continuous at almost
    every past if and only if ab > 0. In that case the entropy lower bounds obtained by continuing
    each recent word by all ones and by all zeros converge to the entropy rate, and for words of
    length n - 1, n ≥ 1, the mean spread of the two predictions is at most
    √(log(P(1ⁿ)/aⁿ)/(2n)) + √(log(P(0ⁿ)/bⁿ)/(2n)). -/
theorem remote_past :
    ((∃ G, IsVersion μ G ∧ ∀ᵐ y ∂(μ.map past), ContinuousAt G y) ↔
      0 < GM s.f * GM fun t => 1 - s.f t) ∧
    (0 < GM s.f * GM (fun t => 1 - s.f t) →
      (∃ H : ℝ, Tendsto (fun n : ℕ => blockEntropy μ n / n) atTop (𝓝 H) ∧
        (∀ n, lowerBound μ n ≤ H) ∧ Tendsto (lowerBound μ) atTop (𝓝 H)) ∧
      ∀ n : ℕ, 1 ≤ n → spread μ (n - 1) ≤
        √(Real.log (runProb μ n true / GM s.f ^ n) / (2 * n)) +
        √(Real.log (runProb μ n false / GM (fun t => 1 - s.f t) ^ n) / (2 * n))) := by
  have h := s.strict hμ h0 h1
  have dual : GM (fun t => 1 - s.f t) = GM s.dual.f := rfl
  have pos (p : 0 < GM s.f * GM fun t => 1 - s.f t) : 0 < GM s.f ∧ 0 < GM s.dual.f := by
    rw [dual] at p
    have a := GM_nonneg s.f
    have b := GM_nonneg s.dual.f
    exact ⟨a.lt_of_ne' fun q => by simp [q] at p, b.lt_of_ne' fun q => by simp [q] at p⟩
  refine ⟨⟨?_, fun p => ?_⟩, fun p => ?_⟩
  · rintro ⟨G, hG, hc⟩
    by_contra q
    have := (mul_nonneg (GM_nonneg s.f) (GM_nonneg fun t => 1 - s.f t)).antisymm (not_lt.mp q)
    exact not_continuous h hG.ae_eq (mul_eq_zero.mp this.symm) hc
  · obtain ⟨ha, hb⟩ := pos p
    exact ⟨limit μ, limit_version h ha hb, limit_continuous h ha hb⟩
  · obtain ⟨ha, hb⟩ := pos p
    have v := (limit_version h ha hb).ae_eq
    exact ⟨⟨_, rate h v, lowerBound_le h v, lowerBound_lim h ha hb⟩,
      fun n hn => spread_le h ha hb hn⟩

/-- The entropy display in the proof of Theorem 1, for every symbol. The conditional probability has
    a version. For every version G the entropy rate exists and equals E h(G). It lies between the
    two finite bounds, and the upper bounds converge to it whether or not ab > 0. -/
theorem entropy_rate :
    (∃ G, IsVersion μ G) ∧ ∀ G, IsVersion μ G →
      Tendsto (fun n : ℕ => blockEntropy μ n / n) atTop
        (𝓝 (∫ ω, Real.binEntropy (G (past ω)) ∂μ)) ∧
      (∀ n, lowerBound μ n ≤ ∫ ω, Real.binEntropy (G (past ω)) ∂μ ∧
        ∫ ω, Real.binEntropy (G (past ω)) ∂μ ≤ upperBound μ n) ∧
      Tendsto (upperBound μ) atTop (𝓝 (∫ ω, Real.binEntropy (G (past ω)) ∂μ)) := by
  have h := s.strict hμ h0 h1
  exact ⟨exists_version h, fun G hG => ⟨rate h hG.ae_eq,
    fun n => ⟨lowerBound_le h hG.ae_eq n, le_upperBound h hG.ae_eq n⟩, upperBound_lim h hG.ae_eq⟩⟩

/-- The certificate after the proof of Theorem 1. Let ab > 0, n ≥ 1, and let ε be at least the bound on
    the mean spread. Then every estimate V between the two extreme predictions after n - 1 bits has
    mean distance at most ε from the conditional probability given the whole past, and the two
    finite entropy bounds, which enclose the entropy rate, differ by at most h(min(ε, 1/2)). -/
theorem certificate (p : 0 < GM s.f * GM fun t => 1 - s.f t) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : √(Real.log (runProb μ n true / GM s.f ^ n) / (2 * n)) +
      √(Real.log (runProb μ n false / GM (fun t => 1 - s.f t) ^ n) / (2 * n)) ≤ ε) :
    (∀ G, IsVersion μ G → ∀ V : (ℤ → Bool) → ℝ, Measurable V →
      (∀ ω, lower μ (recent (n - 1)) ω ≤ V ω ∧ V ω ≤ upper μ (recent (n - 1)) ω) →
      ∫ ω, |G (past ω) - V ω| ∂μ ≤ ε) ∧
    upperBound μ (n - 1) - lowerBound μ (n - 1) ≤ Real.binEntropy (min ε (1 / 2)) := by
  have h := s.strict hμ h0 h1
  have w := ((remote_past s h0 h1 hμ).2 p).2 n hn
  exact ⟨fun G hG V _ hV => (estimate_le h hG.ae_eq (n - 1) hV).trans (w.trans hε),
    gap_le h (w.trans hε)⟩

/-- Quantitative failure of continuity. If a = 0, every version is discontinuous at the past with
    probability at least ∫ f. If b = 0, with probability at least ∫ (1 - f). If a = b = 0, every
    version is discontinuous at every past. -/
theorem discontinuity {G : (Set.Iio (0:ℤ) → Bool) → ℝ} (hG : IsVersion μ G) :
    (GM s.f = 0 →
      ∫ t, s.f t ∂haarAddCircle ≤ (μ.map past).real {y | ¬ ContinuousAt G y}) ∧
    (GM (fun t => 1 - s.f t) = 0 →
      ∫ t, (1 - s.f t) ∂haarAddCircle ≤ (μ.map past).real {y | ¬ ContinuousAt G y}) ∧
    (GM s.f = 0 → GM (fun t => 1 - s.f t) = 0 → ∀ y, ¬ ContinuousAt G y) := by
  have h := s.strict hμ h0 h1
  exact ⟨discontinuity_one h hG.ae_eq, discontinuity_zero h hG.ae_eq,
    nowhere_continuous h hG.ae_eq⟩

end Past
