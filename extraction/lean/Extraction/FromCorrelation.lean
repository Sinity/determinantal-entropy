import Extraction.Anchor

noncomputable section
namespace Extraction
open MeasureTheory Matrix Filter
variable {X J F : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
  [Fintype J] [DecidableEq J] [Field F]

/-- Joint correlation identities imply the pinned hypotheses on any
admissible interval. The anchor and pair densities are unnormalized. -/
theorem pin_correlations (ι : ℝ →+* F) (K : X → X → F)
    (d : (J → X) → ℝ) (u : (J → X) → X → ℝ) (p : (J → X) → X → X → ℝ)
    (h0 : ∀ᵐ a ∂Measure.pi (fun _ : J => μ), ι (d a) = minor K a)
    (h1 : ∀ᵐ z ∂Measure.pi (fun _ : J ⊕ Fin 1 => μ),
      ι (u (z ∘ Sum.inl) (z (.inr 0))) = minor K z)
    (h2 : ∀ᵐ z ∂Measure.pi (fun _ : J ⊕ Fin 2 => μ),
      ι (p (z ∘ Sum.inl) (z (.inr 0)) (z (.inr 1))) = minor K z)
    (h3 : ∀ᵐ z ∂Measure.pi (fun _ : J ⊕ (Unit ⊕ Fin 2) => μ), minor K z = 0)
    (h4 : ∀ᵐ z ∂Measure.pi (fun _ : J ⊕ (Unit ⊕ Fin 3) => μ), minor K z = 0) :
    ∀ᵐ a ∂Measure.pi (fun _ : J => μ), ∀ S : Set X, MeasurableSet S →
      d a ≠ 0 →
      (∀ᵐ y : S ∂μ.comap (Subtype.val : S → X), u a y ≠ 0) →
      (∀ᵐ z : Fin 2 → S ∂Measure.pi (fun _ : Fin 2 => μ.comap (Subtype.val : S → X)),
        p a (z 0) (z 1) ≠ 0) →
      Pinned ι (μ.comap (Subtype.val : S → X)) (fun x y => p a x y / d a)
        (Matrix.of fun i j => K (a i) (a j)) (fun i y => K (a i) y)
        (fun y i => K y (a i)) (fun x y => K x y) := by
  filter_upwards [h0,slices h1,slices h2,slices h3,slices h4] with a e0 e1 e2 e3 e4
  intro S hs hd hu hp
  have nz := (map_ne_zero_iff ι ι.injective).mpr hd
  refine ⟨by change minor K a ≠ 0; rw [← e0]; exact nz,?_,?_,?_,?_⟩
  · have g := (measurePreserving_funUnique (μ.comap (Subtype.val : S → X))
      (Fin 1)).symm.quasiMeasurePreserving.ae (e1 S hs)
    filter_upwards [hu,g] with y hy ey
    change ι (u a y) = minor K (Sum.elim a (fun _ : Fin 1 => y.val)) at ey
    rw [split_minor] at ey
    have ne := (map_ne_zero_iff ι ι.injective).mpr hy
    rw [ey] at ne
    have eq : (fun _ : Fin 1 => y.val) = fun i => (![y] i).val := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [eq] at ne
    exact ne
  · filter_upwards [hp,e2 S hs] with z hz ez
    refine ⟨?_,div_ne_zero hz hd⟩
    change minor K a * ι (p a (z 0) (z 1) / d a) = _
    rw [← e0,map_div₀,mul_div_cancel₀ _ nz]
    rw [split_minor] at ez
    exact ez
  · filter_upwards [e3 S hs] with z hz
    rw [split_minor] at hz
    exact hz
  · filter_upwards [e4 S hs] with z hz
    rw [split_minor] at hz
    exact hz

#print axioms pin_correlations
end Extraction
