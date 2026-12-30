import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory
namespace Extraction
variable {X I J : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    [Fintype I] [Fintype J]

/-- Pull a full-measure relation back along any injective choice of slots.
This also works on an unbounded interval with its original measure. -/
theorem subtuple (f : I → J) (hf : Function.Injective f) {p : (I → X) → Prop}
    (h : ∀ᵐ x ∂Measure.pi (fun _ : I => μ), p x) :
    ∀ᵐ y ∂Measure.pi (fun _ : J => μ), p (y ∘ f) := by
  classical
  let T := ↥((Set.range f)ᶜ : Set J)
  let e : I ⊕ T ≃ J :=
    ((Equiv.ofInjective f hf).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  have h₁ : ∀ᵐ z ∂(Measure.pi (fun _ : I => μ)).prod (Measure.pi (fun _ : T => μ)),
      p z.1 := Measure.quasiMeasurePreserving_fst.ae h
  have h₂ := (measurePreserving_sumPiEquivProdPi
    (fun _ : I ⊕ T => μ)).quasiMeasurePreserving.ae h₁
  have h₃ := (measurePreserving_piCongrLeft (fun _ : J => μ) e).symm.quasiMeasurePreserving.ae h₂
  filter_upwards [h₃] with y hy
  have eq : (fun i => (MeasurableEquiv.piCongrLeft (fun _ : J => X) e).symm y
      (Sum.inl i)) = y ∘ f := by
    funext i
    exact Equiv.piCongrLeft_symm_apply (fun _ => X) e y (.inl i)
  rw [← eq]
  exact hy

theorem simultaneous {p : (I → X) → Prop}
    (h : ∀ᵐ x ∂Measure.pi (fun _ : I => μ), p x) :
    ∀ᵐ y ∂Measure.pi (fun _ : J => μ), ∀ f : I → J, Function.Injective f → p (y ∘ f) := by
  classical
  rw [ae_all_iff]
  intro f
  by_cases hf : Function.Injective f
  · exact (subtuple f hf h).mono fun _ hy _ => hy
  · exact Filter.Eventually.of_forall fun _ h' => (hf h').elim

#print axioms simultaneous
end Extraction
