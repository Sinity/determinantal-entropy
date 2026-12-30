import Extraction.Window
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace Extraction
open MeasureTheory Set Filter Matrix
variable {k j : ℕ} {ρ : ∀ n, Tuple n → ℝ}

lemma join_append (a : Tuple k) (v : Tuple j) : joinRanks a v = Fin.append a v := by
  funext i
  induction i using Fin.addCases <;> simp [joinRanks]

lemma last_one (a : Tuple k) (x : ℝ) :
    lastOne ρ a x = ρ (k+1) (Fin.snoc a x) := by
  rw [lastOne,join_append,Fin.append_right_eq_snoc]
  rfl

lemma last_pair (a : Tuple k) (x y : ℝ) :
    lastPair ρ a x y = ρ (k+2) (Fin.snoc (Fin.snoc a x) y) := by
  have e : ![x,y] = Fin.snoc ![x] y := by funext i; fin_cases i <;> rfl
  rw [lastPair,join_append,e,Fin.append_snoc,Fin.append_right_eq_snoc]
  rfl

lemma snoc_preserving (k : ℕ) :
    MeasurePreserving (fun z : Tuple k × ℝ => (Fin.snoc z.1 z.2 : Tuple (k+1)))
      (volume.prod volume) volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)).symm.comp
    (Measure.measurePreserving_swap (μ := (volume : Measure (Tuple k))) (ν := (volume : Measure ℝ)))
  convert h using 1
  funext z
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

lemma restrict_bound {S : Set ℝ} (hs : MeasurableSet S) {f : ℝ → ℝ}
    (hi : Integrable f) (hn : ∀ x, 0 ≤ f x) :
    Integrable (fun x : S => f x) (localVolume S) ∧
    (∫ x : S, f x ∂localVolume S) ≤ ∫ x, f x := by
  refine ⟨(integrableOn_iff_comap_subtypeVal hs).mp hi.integrableOn,?_⟩
  rw [localVolume,integral_subtype_comap hs f]
  exact setIntegral_le_integral hi (Eventually.of_forall hn)

#print axioms snoc_preserving
#print axioms last_pair
end Extraction
