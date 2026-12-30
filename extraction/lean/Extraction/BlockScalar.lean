import Extraction.Factorial
import Extraction.BlockExclusion
import Extraction.TailPositive

noncomputable section
namespace Extraction
open MeasureTheory Set
variable {k l u : ℕ} {ρ : ∀ n, Tuple n → ℝ}

/-- The ordered top density on the chamber inside the support suffices. -/
theorem scalar_block_impossible (h : LastTwo ρ k)
    {J : Set ℝ} [J.OrdConnected] (o : IsOpen J) (p : J.Nonempty)
    (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t) (hp : ∀ t ∈ J, 0 < w t)
    {c : ℝ} (hc : 0 < c) (l : ℕ) (hu : 0 < u)
    (moment : ∀ i ≤ 2*(tailSize k l u-1), Integrable (fun z : ℝ => z^i * w z))
    (law : ∀ a ∈ pack k J, ∀ x ∈ J, ∀ y ∈ J, (∀ i, a i < x) → x < y →
      lastPair ρ a x y = ∫ z : Tuple l × Tuple u,
        tailModel w c a x y z ∂volume.prod volume) : ¬ Scalar ρ := by
  obtain ⟨L,S,ol,pl,lj,os,ps,sj,sep⟩ := split_window o p
  apply exclude_scalar h.empty h.above (pack k L)
    ((pack_open k ol).measure_ne_zero volume (pack_nonempty k ol pl))
  filter_upwards [h.all_bounds] with a bounds
  specialize bounds S os.measurableSet
  intro ag
  have aj : a ∈ pack k J := ⟨ag.1,fun i => lj (ag.2 i)⟩
  have b (x : S) (i) := sep _ (ag.2 i) _ x.property
  have vj (x : S) := sj x.property
  obtain ⟨hn,hf,hz,ho⟩ := window_properties os ps
  letI := hn
  letI := hf
  letI := ho
  letI := open_no_max os
  haveI : Nonempty S := ps.to_subtype
  have pos (x y : S) (hy : x < y) : 0 < lastPair ρ a x y := by
    rw [law a aj _ (vj x) _ (vj y) (b x) hy]
    exact tail_positive o w hw hp hc aj.1 aj.2 (vj x) (vj y) hy (b x) moment
  refine ⟨S,os.measurableSet,hn,hf,hz,?_,bounds.1,bounds.2.1,bounds.2.2,?_⟩
  · intro x y he
    rcases lt_or_gt_of_ne he with g|g
    · exact pos x y g
    rw [h.swap]
    exact pos y x g
  intro d A R C D pin
  refine pin.no_block o w hw hp (div_pos hc d) aj.1 aj.2 Subtype.val
    (fun _ _ h => h) vj b l hu moment ?_ ?_
  · intro x y
    rw [pinnedPair,pinnedPair,h.swap]
  intro x y hy
  rw [pinnedPair,law a aj _ (vj x) _ (vj y) (b x) hy,← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  unfold tailModel
  split <;> simp [div_mul_eq_mul_div]

#print axioms scalar_block_impossible
end Extraction
