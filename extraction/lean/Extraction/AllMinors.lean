import Extraction.Full

noncomputable section
namespace Extraction
open MeasureTheory Matrix Filter
variable {N n : ℕ}

lemma slice_cons {p : (Fin (n+1) → ℝ) → Prop} (h : ∀ᵐ z ∂volume, p z) :
    ∀ᵐ x : Fin n → ℝ ∂volume, ∀ᵐ y : ℝ ∂volume, p (Fin.cons y x) := by
  have g := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm.quasiMeasurePreserving.ae h
  have a := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae g)
  simpa [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero] using a

/-- Only the shape of the top correlation is used. Descending to the
empty sample determines the otherwise unknown normalizing constant. -/
theorem descend (K : ℝ → ℝ → ℝ) (h : ProjectionLaw volume K N)
    (ρ : (n : ℕ) → (Fin n → ℝ) → ℝ) (c : ℝ)
    (empty : ∀ x, ρ 0 x = 1)
    (top : ∀ᵐ x ∂volume, ρ N x = c * minor K x)
    (recurrence : ∀ j : ℕ, j < N → ∀ᵐ x ∂volume,
      (∫ y : ℝ, ρ (j+1) (Fin.cons y x)) = ((N:ℝ)-j) * ρ j x) :
    c = 1 ∧ ∀ j : ℕ, j ≤ N → ∀ᵐ x ∂volume, ρ j x = minor K x := by
  have all (j : ℕ) (hj : j ≤ N) : ∀ᵐ x ∂volume, ρ j x = c * minor K x := by
    induction hj using Nat.decreasingInduction with
    | self => exact top
    | of_succ j hj ih =>
      filter_upwards [slice_cons ih,recurrence j hj] with x hx he
      have g := integral_congr_ae hx
      rw [he,integral_const_mul,h.contract] at g
      apply mul_left_cancel₀ (show (N:ℝ)-j ≠ 0 from (sub_pos.mpr (by exact_mod_cast hj)).ne')
      rw [g]
      ring
  obtain ⟨x,hx⟩ := (all 0 (Nat.zero_le _)).exists
  rw [empty,minor,det_isEmpty,mul_one] at hx
  refine ⟨hx.symm,fun j hj => ?_⟩
  simpa only [← hx,one_mul] using all j hj

theorem ensemble_minors (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hs : volume {t | 0 < w t} ≠ 0)
    (moment : ∀ i ≤ 2*(N-1), Integrable (fun z : ℝ => z^i * w z))
    (ρ : (n : ℕ) → (Fin n → ℝ) → ℝ) (c : ℝ)
    (empty : ∀ x, ρ 0 x = 1)
    (top : ∀ᵐ x ∂volume, ρ N x = c * density w x)
    (above : ∀ j : ℕ, N < j → ∀ᵐ x ∂volume, ρ j x = 0)
    (recurrence : ∀ j : ℕ, j < N → ∀ᵐ x ∂volume,
      (∫ y : ℝ, ρ (j+1) (Fin.cons y x)) = ((N:ℝ)-j) * ρ j x) :
    c * (gram (N := N) w).det = 1 ∧
      ∀ j : ℕ, ∀ᵐ x ∂volume, ρ j x = minor (kernel N w) x := by
  have hn := gram_ne w hw hs moment
  obtain ⟨norm,le⟩ := descend _ (kernel_law w hw hs moment) ρ
    (c * (gram (N := N) w).det) empty (by
      filter_upwards [top] with x hx
      rw [hx,full_density]
      field_simp) recurrence
  refine ⟨norm,fun j => ?_⟩
  rcases le_or_gt j N with h|h
  · exact le j h
  · filter_upwards [above j h] with x hx
    exact hx.trans (frame_above _ _ x h).symm

#print axioms ensemble_minors
end Extraction
