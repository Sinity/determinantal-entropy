import Extraction.ChartIntegral
import Extraction.Classification

noncomputable section
namespace Extraction
open MeasureTheory List Rank Filter
variable {I : List Bool} {ρ : ∀ n, Tuple n → ℝ} {w : ℝ → ℝ} {c : ℝ}

def marginal (I : List Bool) (w : ℝ → ℝ) {m : ℕ} (a : Tuple m) :=
  ∫ z : Tuple (I.count false), listOrdered w
    (fill I (ofFn (a ∘ _root_.Tuple.sort a)) (ofFn z))

theorem top_from_marginal (hm : Measurable w)
    (moment : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * w z))
    (top : ∀ a, ρ (I.count true) a = c * marginal I w a) : TopLaw I ρ w c := by
  intro m p q a L lab mask ok
  subst I
  obtain ⟨sel,hid⟩ := label_counts a L lab
  subst m
  obtain ⟨e,he⟩ := omitted_order a L lab
  have len := count_bools (L.map kept)
  rw [hid] at len
  rw [← len] at moment
  rw [top,marginal,hidden_change e,← integral_prod _ (chart_integrable w hm a L lab moment)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [← fixed_order a L lab ok,← List.map_ofFn,he,fill_labels]

#print axioms top_from_marginal
end Extraction
