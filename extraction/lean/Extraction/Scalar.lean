import Extraction.AllMinors
import Extraction.SmallSelection

noncomputable section
namespace Extraction
open MeasureTheory Matrix Filter
variable {N : ℕ}

def Scalar (ρ : (n : ℕ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∃ K : ℝ → ℝ → ℂ, Measurable (Function.uncurry K) ∧ Measurable (fun x => K x x) ∧
    ∀ j : ℕ, ∀ᵐ x ∂volume, (ρ (j+1) x : ℂ) = minor K x

theorem scalar_small (ρ : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (f : ℝ → ℝ) (hf : Measurable f)
    (one : ∀ᵐ x ∂volume, ρ 1 x = f (x 0))
    (above : ∀ j : ℕ, ∀ᵐ x ∂volume, ρ (j+2) x = 0) : Scalar ρ := by
  obtain ⟨K,h,m,s,g⟩ := small_kernel f hf
  refine ⟨K,h,m,?_⟩
  rintro (_|j)
  · filter_upwards [one] with x hx
    have e : ![x 0] = x := by funext i; rw [Subsingleton.elim i 0]; rfl
    rw [hx,← s,e]
  · filter_upwards [above j] with x hx
    rw [hx,g,Complex.ofReal_zero]

theorem scalar_full (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t) (hm : Measurable w)
    (hs : volume {t | 0 < w t} ≠ 0)
    (moment : ∀ i ≤ 2*(N-1), Integrable (fun z : ℝ => z^i * w z))
    (ρ : (n : ℕ) → (Fin n → ℝ) → ℝ) (c : ℝ)
    (empty : ∀ x, ρ 0 x = 1)
    (top : ∀ᵐ x ∂volume, ρ N x = c * density w x)
    (above : ∀ j : ℕ, N < j → ∀ᵐ x ∂volume, ρ j x = 0)
    (recurrence : ∀ j : ℕ, j < N → ∀ᵐ x ∂volume,
      (∫ y : ℝ, ρ (j+1) (Fin.cons y x)) = ((N:ℝ)-j) * ρ j x) :
    Scalar ρ := by
  obtain ⟨_,all⟩ := ensemble_minors w hw hs moment ρ c empty top above recurrence
  obtain ⟨h,m⟩ := measurable_kernel N w hm
  refine ⟨fun x y => kernel N w x y,Complex.continuous_ofReal.measurable.comp h,
    Complex.continuous_ofReal.measurable.comp m,fun j => ?_⟩
  filter_upwards [all (j+1)] with x hx
  rw [hx]
  exact Complex.ofRealHom.map_det (Matrix.of fun i j => kernel N w (x i) (x j))

#print axioms scalar_small
#print axioms scalar_full
end Extraction
