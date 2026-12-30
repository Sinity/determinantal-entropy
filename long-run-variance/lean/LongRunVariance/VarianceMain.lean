import LongRunVariance.ProductCircle
import LongRunVariance.ProductMain

noncomputable section
namespace LongRunVariance.Symbol
open Real Filter Propagation

lemma wave_enlarge {m : ℕ} {a b : ℝ} {E : Wave} (h : WaveJet m a E) (u : a ≤ b) :
    WaveJet m b E := by
  obtain ⟨v,e,d,p,q⟩ := h
  exact ⟨v,e,d,p.trans u,q.trans u⟩

theorem shifted_products : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (R : ℝ), ProductGoal n R K := by
  obtain ⟨A,a,f⟩ := error_wave
  obtain ⟨D,d,g⟩ := product_circle
  refine ⟨max A D,le_max_of_le_left a,?_⟩
  intro n R V h e θ u b c
  obtain ⟨E,j,w⟩ := f n h.scale.pos R h.scale.large (rescale R (shifts θ u))
    (box_scaled h.scale (shifts_box b c))
  exact ⟨E,wave_enlarge j (div_le_div_of_nonneg_right (le_max_left _ _) h.scale.rpos.le),
    (g n R V h e θ u b c E w).trans (div_le_div_of_nonneg_right (le_max_right _ _)
      (pow_nonneg h.scale.rpos.le _))⟩

theorem variance_main : MainStatement := by
  obtain ⟨K,k,g⟩ := shifted_products
  exact of_products k (Eventually.of_forall fun n => g n _)

#print axioms shifted_products
#print axioms variance_main
end LongRunVariance.Symbol
