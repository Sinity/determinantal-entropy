import Extraction.LowerEvent

noncomputable section
namespace Extraction
open MeasureTheory Set List
variable {j m : ℕ}

lemma permuted_event (f : Tuple m → ℝ) (hf : Measurable f) (hi : Integrable f)
    (σ : Equiv.Perm (Fin m)) (S : Set (Tuple m)) (hs : MeasurableSet S) :
    (∫ x in S, f (x ∘ σ)) = ∫ y in (fun y : Tuple m => y ∘ σ.symm) ⁻¹' S, f y := by
  have g : Measurable (fun y : Tuple m => y ∘ σ.symm) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  rw [← integral_indicator hs,← integral_indicator (g hs),
    ← (permuted _ (hf.indicator (g hs)) (hi.indicator (g hs)) σ).2.2]
  apply integral_congr_ae
  filter_upwards with a
  have e : (a ∘ σ) ∘ σ.symm = a := by funext i; simp
  have q : a ∘ σ ∈ (fun y : Tuple m => y ∘ σ.symm) ⁻¹' S ↔ a ∈ S := by
    change (a ∘ σ) ∘ σ.symm ∈ S ↔ _
    rw [e]
  by_cases ha : a ∈ S
  · exact (indicator_of_mem ha _).trans (indicator_of_mem (q.mpr ha) _).symm
  exact (indicator_of_notMem ha _).trans (indicator_of_notMem (mt q.mp ha) _).symm

theorem top_event (I : List Bool) (w : ℝ → ℝ) (hw : Measurable w)
    (moment : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * w z))
    (S : Set (Tuple (I.count true))) (hs : MeasurableSet S) :
    (∫ a in S, correlations I w (I.count true) a) =
      (totalMass I.length w)⁻¹ * ∑ σ : Equiv.Perm (Fin (I.count true)),
        ∫ v in (fun v => selected I v ∘ σ.symm) ⁻¹' S, ordered w v := by
  obtain ⟨hm,hi,_⟩ := raw_law I w hw moment
  rw [correlations_top]
  unfold normalizedTop
  rw [integral_const_mul]
  congr 1
  simp_rw [fun a : Tuple (I.count true) => marginal_sum I w a rfl]
  rw [integral_finsetSum _ (fun σ _ => (permuted _ hm hi σ).2.1.integrableOn)]
  apply Finset.sum_congr rfl
  intro σ _
  have g : Measurable (fun y : Tuple (I.count true) => y ∘ σ.symm) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  rw [permuted_event _ hm hi σ S hs,← selected_event I w hw moment _ (g hs)]
  rfl

/-- All ordered j-tuples of distinct selected labels are counted. The
(m-j)! extensions by the unused labels cancel on the two sides. -/
theorem factorial_event (I : List Bool) (w : ℝ → ℝ) (hw : Measurable w)
    (moment : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * w z))
    (mass : 0 < totalMass I.length w) (h : j ≤ I.count true)
    (S : Set (Tuple j)) (hs : MeasurableSet S) :
    ((I.count true-j).factorial : ℝ) * (∫ a in S, correlations I w j a) =
      (totalMass I.length w)⁻¹ * ∑ σ : Equiv.Perm (Fin (I.count true)),
        ∫ v in (fun v => suffix h (selected I v ∘ σ.symm)) ⁻¹' S, ordered w v := by
  rw [← suffix_event I w hw moment mass h S hs,top_event I w hw moment _ (suffix_measurable h hs)]
  rfl

#print axioms factorial_event
end Extraction
