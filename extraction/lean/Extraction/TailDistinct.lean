import Extraction.TwoTails

noncomputable section
namespace Extraction
open Set MeasureTheory Matrix Finset
variable {k l u : ℕ}

lemma append_all {P : ℝ → Prop} {a : Tuple k} {b : Tuple l}
    (h : ∀ i, P (a i)) (g : ∀ j, P (b j)) (i : Fin (k+l)) : P (Fin.append a b i) := by
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact h i
  | right j => rw [Fin.append_right]; exact g j

lemma cons_all {P : ℝ → Prop} {a : Tuple k} {x : ℝ}
    (h : P x) (g : ∀ j, P (a j)) (i : Fin (k+1)) : P ((Fin.cons x a : Tuple (k+1)) i) := by
  induction i using Fin.cases with
  | zero => rw [Fin.cons_zero]; exact h
  | succ j => rw [Fin.cons_succ]; exact g j

lemma tail_inj {a : Tuple k} {z : Tuple l × Tuple u} {x y : ℝ}
    (hy : y < x) (ha : StrictMono a) (b : ∀ i, a i < y)
    (lo : z.1 ∈ lowerSet l a y) (hi : z.2 ∈ upperSet u y) (c : ∀ i, z.2 i < x) :
    Function.Injective (tailTuple a x y z) := by
  have d (i : Fin (k+(l+u))) : Fin.append a (Fin.append z.1 z.2) i < x :=
    append_all (P := fun t => t < x) (fun j => (b j).trans hy)
      (append_all (P := fun t => t < x) (fun j => (lo.2.1 j).trans hy) c) i
  have e (i : Fin (k+(l+u))) : Fin.append a (Fin.append z.1 z.2) i ≠ y :=
    append_all (P := fun t => t ≠ y) (fun j => (b j).ne)
      (append_all (P := fun t => t ≠ y) (fun j => (lo.2.1 j).ne) (fun j => (hi.2 j).ne')) i
  refine Fin.cons_injective_iff.mpr ⟨?_,Fin.cons_injective_iff.mpr ⟨?_,?_⟩⟩
  · rintro ⟨i,g⟩
    exact (cons_all (P := fun t => t < x) hy d i).ne g
  · rintro ⟨i,g⟩
    exact e i g
  · refine Fin.append_injective_iff.mpr ⟨ha.injective, Fin.append_injective_iff.mpr
      ⟨lo.1.injective,hi.1.injective,fun i j => ((lo.2.1 i).trans (hi.2 j)).ne⟩,?_⟩
    exact fun i => append_all (P := fun t => a i ≠ t)
      (fun j => (lo.2.2 j i).ne') (fun j => ((b i).trans (hi.2 j)).ne)

#print axioms tail_inj
end Extraction
