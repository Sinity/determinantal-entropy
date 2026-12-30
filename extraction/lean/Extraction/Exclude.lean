import Extraction.PinScalar

noncomputable section
namespace Extraction
open MeasureTheory Matrix Filter
variable {ρ : (n : ℕ) → (Fin n → ℝ) → ℝ} {n : ℕ}

def localVolume (S : Set ℝ) := volume.comap (Subtype.val : S → ℝ)

/-- The density need only defeat the rank test on a positive-measure
family of anchor tuples, each with its own allowed interval. -/
theorem exclude_scalar (empty : ∀ x, ρ 0 x = 1)
    (hi : ∀ j, n+2 < j → ∀ᵐ x ∂volume, ρ j x = 0)
    (good : Set (Fin n → ℝ)) (hg : volume good ≠ 0)
    (windows : ∀ᵐ a ∂volume, a ∈ good → ∃ S : Set ℝ, MeasurableSet S ∧
      NeZero (localVolume S) ∧ SigmaFinite (localVolume S) ∧ NullSingletonClass (localVolume S) ∧
      (∀ x y : S, x ≠ y → 0 < lastPair ρ a x y) ∧
      (∀ᵐ x : S ∂localVolume S,
        Integrable (fun y : S => lastPair ρ a x y) (localVolume S) ∧
        (∫ y : S, lastPair ρ a x y ∂localVolume S) ≤ lastOne ρ a x) ∧
      Integrable (fun x : S => lastOne ρ a x) (localVolume S) ∧
      (∫ x : S, lastOne ρ a x ∂localVolume S) ≤ 2*ρ n a ∧
      (0 < ρ n a → ∀ (A : Matrix (Fin n) (Fin n) ℂ) (R : Fin n → S → ℂ) (C : S → Fin n → ℂ) (D : S → S → ℂ),
        ¬ Pinned Complex.ofRealHom (localVolume S) (pinnedPair ρ a S) A R C D)) :
    ¬ Scalar ρ := by
  intro h
  obtain ⟨K,hK⟩ := h.represented empty
  have H := hK.pin hi
  apply hg
  refine measure_mono_null ?_ (ae_iff.mp (H.and windows))
  intro a ag pair
  obtain ⟨ha,hw⟩ := pair
  obtain ⟨S,hs,hn,hf,hz,hp,hu,hd,hl,bad⟩ := hw ag
  letI := hn
  letI := hf
  letI := hz
  obtain ⟨d,u,p⟩ := marginal_nonzero (μ := localVolume S)
    (fun x y : S => lastPair ρ a x y) (fun x : S => lastOne ρ a x) (ρ n a) hp hu hd hl
  exact bad d _ _ _ _ (ha S hs d.ne' u p)

#print axioms exclude_scalar
end Extraction
