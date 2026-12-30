import Extraction.UnitGap

noncomputable section
namespace Extraction
open MeasureTheory Set Matrix Filter Topology
variable {r : ℕ}

theorem gap_continuous {J : Set ℝ} [jo : J.OrdConnected]
    (F : Tuple (r+2) → ℝ) (hf : ∀ a, (∀ i, a i ∈ J) → ContinuousAt F a) :
    ContinuousOn (fun p : ℝ × ℝ => gapFactor F p.1 p.2) (J ×ˢ J) := by
  let G (p : ℝ × ℝ) (z : Tuple r) := clusterWeight (innerRanks 0 1 z) *
    F (stretch p.1 p.2 (innerRanks 0 1 z))
  apply continuousOn_integral_of_compact_support (f := G) (k := Icc (0 : Tuple r) 1) isCompact_Icc
  · intro p hp
    apply ContinuousAt.continuousWithinAt
    by_cases hz : p.2 ∈ Icc (0 : Tuple r) 1
    · let A (q : (ℝ × ℝ) × Tuple r) := stretch q.1.1 q.1.2 (innerRanks 0 1 q.2)
      have ca : Continuous A := by
        apply continuous_pi
        intro i
        have h := (continuous_apply i).comp ((inner_continuous 0 1 r).comp
          (continuous_snd (X := ℝ × ℝ)))
        exact ((continuous_fst.snd.sub continuous_fst.fst).mul h).add continuous_fst.fst
      have g : ∀ i, A p i ∈ J := fun i =>
        jo.uIcc_subset hp.1.1 hp.1.2 (stretch_between (box_inner p.2 hz i))
      exact ((weight_continuous r).comp continuous_snd).continuousAt.mul
        ((hf _ g).comp ca.continuousAt)
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [continuous_snd.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds hz)]
        with q hq
      simp only [Function.uncurry,G,weight_zero _ hq,zero_mul]
  · intro p z _ hz
    simp [G,weight_zero z hz]

#print axioms gap_continuous
end Extraction
