import Extraction.Unsort

noncomputable section
namespace Extraction
open MeasureTheory Set Matrix Filter
variable {m n : ℕ}

def totalMass (N : ℕ) (w : ℝ → ℝ) := ∫ a : Tuple N, ordered w a

lemma ordered_integrable (w : ℝ → ℝ) (hw : Measurable w)
    (moment : ∀ i ≤ 2*(n-1), Integrable (fun z : ℝ => z^i * w z)) :
    Integrable (ordered (n := n) w) := by
  apply (integrable_density (n := n) w hw (moment_weight w moment)).mono
    (measurable_ordered w hw n).aestronglyMeasurable
  filter_upwards with a
  unfold ordered
  split <;> simp

lemma ordered_nonneg (w : ℝ → ℝ) (hn : ∀ t, 0 ≤ w t) (v : Tuple n) : 0 ≤ ordered w v := by
  unfold ordered
  split
  · exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => hn _)
  · exact le_rfl

lemma mass_positive (n : ℕ) (w : ℝ → ℝ) (hw : Measurable w) (hn : ∀ t, 0 ≤ w t)
    {J : Set ℝ} (o : IsOpen J) (p : J.Nonempty) (hp : ∀ t ∈ J, 0 < w t)
    (moment : ∀ i ≤ 2*(n-1), Integrable (fun z : ℝ => z^i * w z)) : 0 < totalMass n w := by
  rw [totalMass,integral_pos_iff_support_of_nonneg (ordered_nonneg w hn) (ordered_integrable w hw moment)]
  apply lt_of_lt_of_le ((pack_open n o).measure_pos volume (pack_nonempty n o p))
  apply measure_mono
  intro v hv
  rw [Function.mem_support,ordered,if_pos hv.1,density]
  exact (mul_pos (sq_pos_of_ne_zero (det_vandermonde_ne_zero_iff.mpr hv.1.injective))
    (Finset.prod_pos fun i _ => hp _ (hv.2 i))).ne'

lemma interleaving (e : Fin (m+n) ≃ Fin m ⊕ Fin n) :
    MeasurePreserving (fun z : Tuple m × Tuple n => Sum.elim z.1 z.2 ∘ e)
      (volume.prod volume) volume := by
  let g := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm
  let b := (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => ℝ) e).symm
  have hg : MeasurePreserving g ((volume : Measure (Tuple m)).prod (volume : Measure (Tuple n))) volume :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ => volume)
  have hb : MeasurePreserving b volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).symm
  convert hb.comp hg using 1
  funext y i
  exact (Equiv.piCongrLeft_symm_apply (fun _ => ℝ) e (g y) i).symm

theorem raw_law (I : List Bool) (w : ℝ → ℝ) (hw : Measurable w)
    (moment : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * w z)) :
    Measurable (raw (m := I.count true) I w) ∧ Integrable (raw (m := I.count true) I w) ∧
    (∫ x : Tuple (I.count true), raw I w x) = totalMass I.length w := by
  obtain ⟨e,g⟩ := rank_coordinates I rfl rfl
  have len := count_bools I
  rw [← len] at moment
  have h := (interleaving e).integrable_comp_of_integrable (ordered_integrable w hw moment)
  have t := (measurable_ordered w hw _).comp (interleaving e).measurable
  unfold raw
  simp_rw [g,ordered_list]
  refine ⟨t.stronglyMeasurable.integral_prod_right'.measurable,h.integral_prod_left,?_⟩
  rw [← len,totalMass,hidden_change e]
  exact (integral_prod _ h).symm
  
#print axioms mass_positive
#print axioms raw_law
end Extraction
