import Extraction.Scalar
import Extraction.FromCorrelation

noncomputable section
namespace Extraction
open MeasureTheory Matrix Filter
variable {ρ : (n : ℕ) → (Fin n → ℝ) → ℝ} {K : ℝ → ℝ → ℂ}
  {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def Represents (K : ℝ → ℝ → ℂ) (ρ : (n : ℕ) → (Fin n → ℝ) → ℝ) :=
  ∀ j : ℕ, ∀ᵐ x ∂volume, (ρ j x : ℂ) = minor K x

lemma Scalar.represented (h : Scalar ρ) (empty : ∀ x, ρ 0 x = 1) :
    ∃ K, Represents K ρ := by
  obtain ⟨K,_,_,g⟩ := h
  refine ⟨K,?_⟩
  rintro (_|j)
  · filter_upwards with x
    rw [empty,minor,det_isEmpty,Complex.ofReal_one]
  · exact g j

lemma Represents.labels (h : Represents K ρ) (e : Fin n ≃ I) :
    ∀ᵐ z ∂Measure.pi (fun _ : I => (volume : Measure ℝ)),
      (ρ n (z ∘ e) : ℂ) = minor K z := by
  have g := (volume_measurePreserving_piCongrLeft (fun _ : I => ℝ) e).symm.quasiMeasurePreserving.ae (h n)
  filter_upwards [g] with z hz
  have eq : (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) e).symm z = z ∘ e := by
    funext i
    exact Equiv.piCongrLeft_symm_apply _ _ _ _
  rw [eq] at hz
  exact hz.trans (det_submatrix_equiv_self e (Matrix.of fun i j => K (z i) (z j)))

lemma Represents.above (h : Represents K ρ) (hn : n < Fintype.card I)
    (hi : ∀ j, n < j → ∀ᵐ x ∂volume, ρ j x = 0) :
    ∀ᵐ z ∂Measure.pi (fun _ : I => (volume : Measure ℝ)), minor K z = 0 := by
  let e := (Fintype.equivFin I).symm
  have g := (volume_measurePreserving_piCongrLeft (fun _ : I => ℝ) e).symm.quasiMeasurePreserving.ae
    (hi _ hn)
  filter_upwards [h.labels e,g] with z hz hy
  have eq : (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) e).symm z = z ∘ e := by
    funext i
    exact Equiv.piCongrLeft_symm_apply _ _ _ _
  rw [eq] at hy
  rw [← hz,hy,Complex.ofReal_zero]

def joinRanks {j : ℕ} (a : Fin n → ℝ) (x : Fin j → ℝ) :=
  Sum.elim a x ∘ (finSumFinEquiv : Fin n ⊕ Fin j ≃ Fin (n+j)).symm

lemma join_split {j : ℕ} (z : Fin n ⊕ Fin j → ℝ) :
    joinRanks (z ∘ Sum.inl) (z ∘ Sum.inr) = z ∘ finSumFinEquiv.symm := by
  have e : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
    funext i
    cases i <;> rfl
  rw [joinRanks,e]

#print axioms Represents.labels
#print axioms Represents.above
end Extraction
