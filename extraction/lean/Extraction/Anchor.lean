import Extraction.Palm
import Mathlib.Dynamics.Ergodic.MeasurePreserving

noncomputable section
namespace Extraction
open MeasureTheory Matrix Filter
variable {X J I F : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
  [Fintype I] [Fintype J] [Field F]

/-- Pull a joint identity down to almost every anchor tuple. The moving
points may afterwards be restricted to any measurable interval, including
an interval chosen using the anchors. -/
theorem slices {p : (J ⊕ I → X) → Prop}
    (h : ∀ᵐ z ∂Measure.pi (fun _ : J ⊕ I => μ), p z) :
    ∀ᵐ a ∂Measure.pi (fun _ : J => μ), ∀ S : Set X, MeasurableSet S →
      ∀ᵐ y ∂Measure.pi (fun _ : I => μ.comap (Subtype.val : S → X)),
        p (Sum.elim a (fun i => (y i).val)) := by
  have H := (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : J ⊕ I => μ)).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod H] with a ha
  intro S hs
  have r : ∀ᵐ z ∂Measure.pi (fun _ : I => μ.restrict S), p (Sum.elim a z) := by
    rw [← Measure.restrict_pi_pi (fun _ : I => μ) (fun _ => S)]
    exact ae_restrict_of_ae ha
  exact (measurePreserving_pi (fun _ : I => μ.comap (Subtype.val : S → X))
    (fun _ => μ.restrict S) (fun _ => measurePreserving_subtypeVal hs)).quasiMeasurePreserving.ae r

variable [DecidableEq J] [DecidableEq I]

lemma split_minor (K : X → X → F) (a : J → X) (x : I → X) :
    minor K (Sum.elim a x) = anchored (Matrix.of fun i j => K (a i) (a j))
      (fun i y => K (a i) y) (fun y i => K y (a i)) K x := by
  unfold minor anchored
  apply congrArg Matrix.det
  ext i j
  cases i <;> cases j <;> rfl

#print axioms slices
#print axioms split_minor
end Extraction
