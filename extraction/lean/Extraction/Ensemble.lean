import Extraction.FactorialEvents
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

noncomputable section
namespace Extraction
open MeasureTheory Set List Filter

/-- Scalar kernel for the retained ranks. For each positive order we
require an integrable density of the actual factorial moment measure
agreeing almost everywhere with the kernel minors. -/
def HasScalarKernel (I : List Bool) (w : ℝ → ℝ) : Prop :=
  ∃ K : ℝ → ℝ → ℂ, Measurable (Function.uncurry K) ∧ Measurable (fun x => K x x) ∧
    ∀ j : ℕ, ∃ f : Tuple (j+1) → ℝ, Integrable f ∧
      (∀ S, MeasurableSet S → (∫ x in S, f x) = factorialMoment I w S) ∧
      ∀ᵐ a ∂volume, (f a : ℂ) = minor K a

theorem kernel_iff (I : List Bool) (w : ℝ → ℝ) (hw : Measurable w) (hn : ∀ t, 0 ≤ w t)
    (moment : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * w z))
    (mass : 0 < totalMass I.length w) :
    HasScalarKernel I w ↔ Scalar (correlations I w) := by
  have law := correlation_law I w hw hn mass moment
  constructor
  · rintro ⟨K,h,d,g⟩
    refine ⟨K,h,d,fun j => ?_⟩
    obtain ⟨f,i,e,r⟩ := g j
    have q := Integrable.ae_eq_of_forall_setIntegral_eq _ _ i (law.finite (j+1))
      (fun S hs _ => (e S hs).trans (correlation_event I w hw moment mass S hs).symm)
    filter_upwards [q,r] with x hx hr
    rw [← hx,hr]
  · rintro ⟨K,h,d,g⟩
    exact ⟨K,h,d,fun j => ⟨_,law.finite (j+1),correlation_event I w hw moment mass,g j⟩⟩

/-- The order-statistic selection theorem. The weight is only required
to be positive and continuous inside J. Its values elsewhere are ignored. -/
theorem ensemble (I : List Bool) {J : Set ℝ} [J.OrdConnected] (o : IsOpen J)
    (p : J.Nonempty) (w : ℝ → ℝ) (hp : ∀ t ∈ J, 0 < w t) (hc : ContinuousOn w J)
    (moment : ∀ i ≤ 2*(I.length-1), IntegrableOn (fun z : ℝ => z^i * w z) J) :
    HasScalarKernel I (J.indicator w) ↔ I.count true ≤ 1 ∨ I.count true = I.length := by
  have hm : Measurable (J.indicator w) := by
    apply measurable_of_restrict_of_restrict_compl o.measurableSet
    · have h : J.domRestrict (J.indicator w) = J.domRestrict w := by
        funext x
        exact indicator_of_mem x.property _
      rw [h]
      exact hc.domRestrict.measurable
    · have h : Jᶜ.domRestrict (J.indicator w) = fun _ => 0 := by
        funext x
        exact indicator_of_notMem x.property _
      rw [h]
      exact measurable_const
  have hn : ∀ t, 0 ≤ J.indicator w t := fun t => by
    by_cases h : t ∈ J
    · rw [indicator_of_mem h]; exact (hp t h).le
    rw [indicator_of_notMem h]
  have pos : ∀ t ∈ J, 0 < J.indicator w t :=
    fun t h => by rw [indicator_of_mem h]; exact hp t h
  have cont : ∀ t ∈ J, ContinuousAt (J.indicator w) t := by
    intro t h
    apply (hc.continuousAt (o.mem_nhds h)).congr
    filter_upwards [o.mem_nhds h] with z hz
    exact (indicator_of_mem hz w).symm
  have mom : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * J.indicator w z) := by
    intro i hi
    apply ((moment i hi).integrable_indicator o.measurableSet).congr
    filter_upwards with z
    by_cases h : z ∈ J <;> simp [h]
  rw [kernel_iff I _ hm hn mom (mass_positive _ _ hm hn o p pos mom)]
  exact selecting_ranks I o p _ hm hn pos cont mom

#print axioms ensemble
end Extraction
