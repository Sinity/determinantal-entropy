import Extraction.Splice
import Extraction.Weave

noncomputable section
namespace Extraction
open List MeasureTheory
variable {α : Type} {m n : ℕ}

lemma weave_sublist (I : List Bool) (x z : List α) (hx : x.length = I.count true)
    (hz : z.length = I.count false) : x.Sublist (weave I x z) := by
  induction I generalizing x z with
  | nil => simp at hx; simp [hx]
  | cons b I h =>
    cases b
    · cases z with
      | nil => simp at hz
      | cons t z =>
        simp at hx hz
        exact (h x z hx hz).cons t
    · cases x with
      | nil => exact List.nil_sublist _
      | cons t x =>
        simp at hx hz
        exact (h x z hx hz).cons₂ t

def raw (I : List Bool) (w : ℝ → ℝ) (a : Tuple m) :=
  ∫ z : Tuple (I.count false), listOrdered w (fill I (ofFn a) (ofFn z))

lemma raw_zero (I : List Bool) (w : ℝ → ℝ) (a : Tuple m)
    (hm : I.count true = m) (h : ¬ StrictMono a) : raw I w a = 0 := by
  unfold raw
  apply integral_eq_zero_of_ae
  filter_upwards with z
  apply if_neg
  intro g
  have p := (list_pairwise _).mp g
  rw [← weave_fill _ _ _ (by simp [hm]) (by simp)] at p
  exact h (List.pairwise_ofFn.mp (p.sublist (weave_sublist _ _ _ (by simp [hm]) (by simp))))

lemma sorted_unique (a : Tuple m) (σ : Equiv.Perm (Fin m)) (h : StrictMono (a ∘ σ)) :
    σ = _root_.Tuple.sort a := by
  have g : a ∘ σ = a ∘ _root_.Tuple.sort a :=
    _root_.Tuple.unique_monotone h.monotone (_root_.Tuple.monotone_sort a)
  have f : Function.Injective a := by
    intro i j e
    have d : σ.symm i = σ.symm j := h.injective (by simpa using e)
    exact σ.symm.injective d
  exact Equiv.ext fun i => f (congrFun g i)

theorem marginal_sum (I : List Bool) (w : ℝ → ℝ) (a : Tuple m) (hm : I.count true = m) :
    marginal I w a = ∑ σ : Equiv.Perm (Fin m), raw I w (a ∘ σ) := by
  rw [Finset.sum_eq_single (_root_.Tuple.sort a)]
  · rfl
  · intro σ _ ne
    exact raw_zero I w _ hm (mt (sorted_unique a σ) ne)
  · simp

#print axioms marginal_sum
end Extraction
