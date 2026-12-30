import Extraction.Selection

noncomputable section
namespace Extraction
open MeasureTheory List Set
variable {m n : ℕ}

def readRanks : List Bool → List ℝ → List ℝ
  | true :: I, x :: xs => x :: readRanks I xs
  | false :: I, _ :: xs => readRanks I xs
  | _, _ => []

lemma read_fill (I : List Bool) (x z : List ℝ) (hx : x.length = I.count true) :
    readRanks I (fill I x z) = x := by
  induction I generalizing x z with
  | nil => simp at hx; simp [hx,fill,readRanks]
  | cons b I h =>
    cases b
    · simp at hx
      exact h x z.tail hx
    · cases x <;> simp at hx
      simp [fill,readRanks,h _ _ hx]

abbrev totalRanks (I : List Bool) := I.count true + I.count false

def selected (I : List Bool) (v : Tuple (totalRanks I)) : Tuple (I.count true) :=
  fun i => (readRanks I (ofFn v))[i.val]?.getD 0

lemma selected_fill (I : List Bool) (a : Tuple (I.count true)) (z : Tuple (I.count false))
    {v : Tuple (totalRanks I)} (hv : fill I (ofFn a) (ofFn z) = ofFn v) :
    selected I v = a := by
  funext i
  simp [selected,← hv,read_fill I _ _ (by simp : (ofFn a).length = I.count true),
    List.getElem?_eq_getElem,i.isLt]

lemma selected_measurable (I : List Bool) : Measurable (selected I) := by
  obtain ⟨e,g⟩ := rank_coordinates I rfl rfl
  have eq (v : Tuple (totalRanks I)) : selected I v = fun i => v (e.symm (.inl i)) := by
    apply selected_fill I _ (fun j => v (e.symm (.inr j)))
    rw [g]
    apply congrArg ofFn
    funext j
    generalize h : e j = r
    have q : e.symm r = j := by rw [← h,e.symm_apply_apply]
    cases r <;> simpa [Function.comp_def,h,q]
  rw [funext eq]
  exact measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem selected_event (I : List Bool) (w : ℝ → ℝ) (hw : Measurable w)
    (moment : ∀ i ≤ 2*(I.length-1), Integrable (fun z : ℝ => z^i * w z))
    (S : Set (Tuple (I.count true))) (hs : MeasurableSet S) :
    (∫ v in selected I ⁻¹' S, ordered w v) = ∫ a in S, raw I w a := by
  obtain ⟨e,g⟩ := rank_coordinates I rfl rfl
  rw [← count_bools I] at moment
  have h := (selected_measurable I) hs
  have i := (interleaving e).integrable_comp_of_integrable ((ordered_integrable w hw moment).indicator h)
  rw [← integral_indicator h,hidden_change e,← integral_indicator hs]
  apply (integral_prod _ i).trans
  apply integral_congr_ae
  filter_upwards with a
  have eq (z : Tuple (I.count false)) := selected_fill I a z (g a z)
  by_cases ha : a ∈ S <;> simp [Set.indicator,Set.mem_preimage,eq,ha,raw,g,ordered_list]

#print axioms selected_event
end Extraction
