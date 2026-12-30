import Extraction.PowerBlock

noncomputable section
namespace Extraction
open MeasureTheory Finset
open scoped Classical
variable {k l u : ℕ}

abbrev Tuple (k : ℕ) := Fin k → ℝ
abbrev tailSize (k l u : ℕ) := k+(l+u)+2

def tailTuple (a : Tuple k) (x y : ℝ) (z : Tuple l × Tuple u) : Tuple (tailSize k l u) :=
  Fin.cons x (Fin.cons y (Fin.append a (Fin.append z.1 z.2)))

lemma tail_swap (a : Tuple k) (x y : ℝ) (z : Tuple l × Tuple u) (w : ℝ → ℝ) :
    density w (tailTuple a y x z) = density w (tailTuple a x y z) := by
  unfold tailTuple
  rw [← Fin.cons_cons_comp_swap_zero_one x y,density_perm]

def lowerSet (l : ℕ) (a : Tuple k) (x : ℝ) : Set (Tuple l) :=
  {z | StrictMono z ∧ (∀ i, z i < x) ∧ ∀ i j, z i < a j}

def upperSet (u : ℕ) (y : ℝ) : Set (Tuple u) :=
  {z | StrictMono z ∧ ∀ i, y < z i}

def tailModel (w : ℝ → ℝ) (c : ℝ) (a : Tuple k) (x y : ℝ) (z : Tuple l × Tuple u) :=
  if z.1 ∈ lowerSet l a x ∧ z.2 ∈ upperSet u y then
    c * density w (tailTuple a x y z) else 0

lemma tail_mono (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t) {c : ℝ} (hc : 0 ≤ c)
    (a : Tuple k) {x y : ℝ} (hy : y < x) (z : Tuple l × Tuple u) :
    tailModel w c a y x z ≤ tailModel w c a x y z := by
  unfold tailModel
  rw [tail_swap a x y]
  split
  · rename_i h
    have g : z.1 ∈ lowerSet l a x ∧ z.2 ∈ upperSet u y :=
      ⟨⟨h.1.1,fun i => (h.1.2.1 i).trans hy,h.1.2.2⟩,
       h.2.1,fun i => hy.trans (h.2.2 i)⟩
    rw [if_pos g]
  · split
    · exact mul_nonneg hc (mul_nonneg (sq_nonneg _) (prod_nonneg fun _ _ => hw _))
    · exact le_rfl

#print axioms tail_mono
end Extraction
