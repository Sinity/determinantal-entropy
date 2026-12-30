import Extraction.Correlations

noncomputable section
namespace Extraction
open MeasureTheory Set List Filter

theorem correlation_law (I : List Bool) (w : ℝ → ℝ) (hm : Measurable w)
    (hn : ∀ t, 0 ≤ w t) (mass : 0 < totalMass I.length w)
    (moment : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * w z)) :
    RankLaw I (correlations I w) w (totalMass I.length w)⁻¹ := by
  refine ⟨correlations_empty I w hm moment mass,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j a
    unfold correlations
    split
    · exact down_nonneg (normalizedTop I w)
        (fun _ x => mul_nonneg (inv_nonneg.mpr mass.le) (marginal_nonneg I w hn x)) _ _ _
    exact le_rfl
  · intro j
    by_cases h : j ≤ I.count true
    · exact (correlations_integral I w hm moment mass j h).1
    rw [correlations,if_neg h]
    exact measurable_const
  · intro j
    by_cases h : j ≤ I.count true
    · exact (correlations_integral I w hm moment mass j h).2.1
    rw [correlations,if_neg h]
    exact integrable_zero _ _ _
  · intro j hj
    rw [correlations,if_neg hj.not_ge]
    exact Eventually.of_forall fun _ => rfl
  · intro j a b h
    unfold correlations
    split
    · exact down_symm (normalizedTop I w)
        (fun _ x y g => congrArg ((totalMass I.length w)⁻¹ * ·) (marginal_symm I w x y g)) _ _ _ _ h
    rfl
  · exact fun j hj => Eventually.of_forall (correlations_contract I w j hj)
  · apply top_from_marginal hm moment
    rw [correlations_top]
    exact fun _ => rfl

/-- Selecting order statistics of a Vandermonde-square ensemble.
True bits mark the retained ranks in increasing order. The correlations
are constructed from the ordered density, including its normalization. -/
theorem selecting_ranks (I : List Bool) {J : Set ℝ} [J.OrdConnected]
    (o : IsOpen J) (p : J.Nonempty) (w : ℝ → ℝ) (hm : Measurable w)
    (hn : ∀ t, 0 ≤ w t) (hp : ∀ t ∈ J, 0 < w t)
    (hc : ∀ t ∈ J, ContinuousAt w t)
    (moment : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * w z)) :
    Scalar (correlations I w) ↔ I.count true ≤ 1 ∨ I.count true = I.length := by
  have mass := mass_positive I.length w hm hn o p hp moment
  exact classification (correlation_law I w hm hn mass moment) (inv_pos.mpr mass)
    o p hm hn hp hc moment

#print axioms correlation_law
#print axioms selecting_ranks
end Extraction
