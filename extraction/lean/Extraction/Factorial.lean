import Extraction.Last

noncomputable section
namespace Extraction
open MeasureTheory Set Filter
variable {k : ℕ} {ρ : ∀ n, Tuple n → ℝ}

/-- The two last contractions of a fixed-count factorial density. -/
structure LastTwo (ρ : ∀ n, Tuple n → ℝ) (k : ℕ) : Prop where
  empty : ∀ a, ρ 0 a = 1
  above : ∀ j, k+2 < j → ∀ᵐ a ∂volume, ρ j a = 0
  nonneg : ∀ j, ∀ a, 0 ≤ ρ j a
  finite : ∀ j, Integrable (ρ j)
  two : ∀ᵐ a ∂volume, (∫ x : ℝ, ρ (k+1) (Fin.snoc a x)) = 2 * ρ k a
  one : ∀ᵐ b ∂volume, (∫ y : ℝ, ρ (k+2) (Fin.snoc b y)) = ρ (k+1) b
  swap : ∀ (a : Tuple k) x y, lastPair ρ a x y = lastPair ρ a y x

lemma LastTwo.all_bounds (h : LastTwo ρ k) :
    ∀ᵐ a : Tuple k ∂volume, ∀ S : Set ℝ, MeasurableSet S →
      (∀ᵐ x : S ∂localVolume S,
        Integrable (fun y : S => lastPair ρ a x y) (localVolume S) ∧
        (∫ y : S, lastPair ρ a x y ∂localVolume S) ≤ lastOne ρ a x) ∧
      Integrable (fun x : S => lastOne ρ a x) (localVolume S) ∧
      (∫ x : S, lastOne ρ a x ∂localVolume S) ≤ 2*ρ k a := by
  have i := ((snoc_preserving k).integrable_comp_of_integrable (h.finite (k+1))).prod_right_ae
  have j := ((snoc_preserving (k+1)).integrable_comp_of_integrable (h.finite (k+2))).prod_right_ae
  have g := Measure.ae_ae_of_ae_prod ((snoc_preserving k).quasiMeasurePreserving.ae (j.and h.one))
  filter_upwards [i,g,h.two] with a ia ga ta
  intro S hs
  simp only [last_one,last_pair,← ta]
  refine ⟨?_,restrict_bound (f := fun x => ρ (k+1) (Fin.snoc a x)) hs ia (fun _ => h.nonneg _ _)⟩
  have r := (measurePreserving_subtypeVal (μa := volume) hs).quasiMeasurePreserving.ae
    (ae_restrict_of_ae ga)
  filter_upwards [r] with x hx
  obtain ⟨ix,ex⟩ := hx
  change (∫ y : ℝ, ρ (k+2) (Fin.snoc (Fin.snoc a x.val) y)) = ρ (k+1) (Fin.snoc a x.val) at ex
  rw [← ex]
  exact restrict_bound (f := fun y => ρ (k+2) (Fin.snoc (Fin.snoc a x.val) y))
    hs ix (fun _ => h.nonneg _ _)

#print axioms LastTwo.all_bounds
end Extraction
