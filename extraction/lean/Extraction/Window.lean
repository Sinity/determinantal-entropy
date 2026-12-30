import Extraction.Exclude
import Extraction.Pack

noncomputable section
namespace Extraction
open MeasureTheory Set

lemma window_properties {S : Set ℝ} (o : IsOpen S) (p : S.Nonempty) :
    NeZero (localVolume S) ∧ SigmaFinite (localVolume S) ∧
    NullSingletonClass (localVolume S) ∧ Measure.IsOpenPosMeasure (localVolume S) := by
  haveI : Nonempty S := p.to_subtype
  haveI : Measure.IsOpenPosMeasure (localVolume S) :=
    Measure.IsOpenPosMeasure.comap volume o.isOpenEmbedding_subtypeVal
  refine ⟨inferInstance,?_,?_,inferInstance⟩
  · unfold localVolume
    infer_instance
  · constructor
    intro x
    rw [localVolume,o.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply,
      Set.image_singleton,measure_singleton]

lemma split_window {J : Set ℝ} (o : IsOpen J) (p : J.Nonempty) :
    ∃ L S : Set ℝ, IsOpen L ∧ L.Nonempty ∧ L ⊆ J ∧ IsOpen S ∧ S.Nonempty ∧ S ⊆ J ∧
    ∀ x ∈ L, ∀ y ∈ S, x < y := by
  obtain ⟨x,hx⟩ := p
  letI := open_no_max o
  obtain ⟨y,hy⟩ := exists_gt (⟨x,hx⟩ : J)
  obtain ⟨t,ht,ht'⟩ := exists_between (show x < y.val from hy)
  exact ⟨J ∩ Iio t,J ∩ Ioi t,o.inter isOpen_Iio,⟨x,hx,ht⟩,inter_subset_left,
    o.inter isOpen_Ioi,⟨y.val,y.property,ht'⟩,inter_subset_left,
    fun _ h _ g => lt_trans h.2 g.2⟩

#print axioms window_properties
#print axioms split_window
end Extraction
