import Mathlib.Tactic.FinCases
import Extraction.Relabel
import Extraction.PairPositive

noncomputable section
namespace Extraction
open MeasureTheory Matrix Filter
variable {ρ : (n : ℕ) → (Fin n → ℝ) → ℝ} {K : ℝ → ℝ → ℂ}
  {n : ℕ}

def lastOne (ρ : (n : ℕ) → (Fin n → ℝ) → ℝ) (a : Fin n → ℝ) (x : ℝ) :=
  ρ (n+1) (joinRanks a ![x])

def lastPair (ρ : (n : ℕ) → (Fin n → ℝ) → ℝ) (a : Fin n → ℝ) (x y : ℝ) :=
  ρ (n+2) (joinRanks a ![x,y])

def pinnedPair (ρ : (n : ℕ) → (Fin n → ℝ) → ℝ) (a : Fin n → ℝ) (S : Set ℝ)
    (x y : S) := lastPair ρ a x y / ρ n a

theorem Represents.pin (h : Represents K ρ)
    (hi : ∀ j, n+2 < j → ∀ᵐ x ∂volume, ρ j x = 0) :
    ∀ᵐ a : Fin n → ℝ ∂volume, ∀ S : Set ℝ, MeasurableSet S →
      ρ n a ≠ 0 →
      (∀ᵐ y : S ∂volume.comap (Subtype.val : S → ℝ), lastOne ρ a y ≠ 0) →
      (∀ᵐ z : Fin 2 → S ∂Measure.pi (fun _ : Fin 2 => volume.comap (Subtype.val : S → ℝ)),
        lastPair ρ a (z 0) (z 1) ≠ 0) →
      Pinned Complex.ofRealHom (volume.comap (Subtype.val : S → ℝ)) (pinnedPair ρ a S)
        (Matrix.of fun i j => K (a i) (a j)) (fun i y => K (a i) y)
        (fun y i => K y (a i)) (fun x y => K x y) := by
  apply pin_correlations (μ := volume) Complex.ofRealHom K (ρ n) (lastOne ρ) (lastPair ρ)
  · exact h n
  · filter_upwards [h.labels (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n+1)).symm] with z hz
    have e : ![z (.inr 0)] = z ∘ Sum.inr := by
      funext i; rw [Subsingleton.elim i 0]; rfl
    rw [lastOne,e,join_split]
    exact hz
  · filter_upwards [h.labels (finSumFinEquiv : Fin n ⊕ Fin 2 ≃ Fin (n+2)).symm] with z hz
    have e : ![z (.inr 0),z (.inr 1)] = z ∘ Sum.inr := by
      funext i; fin_cases i <;> rfl
    rw [lastPair,e,join_split]
    exact hz
  · exact h.above (by simp <;> omega) hi
  · exact h.above (by simp <;> omega) hi

#print axioms Represents.pin
end Extraction
