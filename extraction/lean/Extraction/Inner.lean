import Mathlib.MeasureTheory.Group.Integral
import Extraction.ChamberLists
import Extraction.TailDistinct
import Extraction.Pack
import Extraction.Ordered
import Mathlib.Order.Fin.Tuple
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
namespace Extraction
open MeasureTheory Set Matrix
variable {r : ℕ}

def innerRanks (x y : ℝ) (z : Tuple r) : Tuple (r+2) :=
  Fin.cons x (Fin.snoc z y)

lemma inner_order (x y : ℝ) (z : Tuple r) :
    StrictMono (innerRanks x y z) ↔ x < y ∧ z ∈ pack r (Ioo x y) := by
  rw [innerRanks,Fin.strictMono_cons,Fin.snoc_eq_append,increasing_append]
  constructor
  · rintro ⟨h,g,_,b⟩
    refine ⟨?_,g,fun i => ⟨?_,b i 0⟩⟩
    · simpa using h (Fin.natAdd r (0 : Fin 1))
    · simpa using h (Fin.castAdd 1 i)
  · rintro ⟨h,g,b⟩
    refine ⟨append_all (P := fun t => x < t) (fun i => (b i).1) ?_,g,?_,?_⟩
    · intro i
      rw [Subsingleton.elim i 0]
      exact h
    · intro i j hij
      exact False.elim (hij.ne (by omega))
    · intro i j
      rw [show j = 0 by omega]
      exact (b i).2

def stretch (x y : ℝ) (z : Tuple r) : Tuple r := fun i => (y-x)*z i + x

lemma stretch_inner (x y : ℝ) (z : Tuple r) :
    innerRanks x y (stretch x y z) = stretch x y (innerRanks 0 1 z) := by
  let f (t : ℝ) := (y-x)*t+x
  change _ = f ∘ Fin.cons 0 (Fin.snoc z 1)
  rw [Fin.comp_cons,Fin.comp_snoc,show f 0 = x by simp [f],show f 1 = y by simp [f]]
  rfl

lemma stretch_integral (x y : ℝ) (h : x < y) (f : Tuple r → ℝ) :
    (∫ z, f z) = (y-x)^r * ∫ z, f (stretch x y z) := by
  let a : Tuple r := fun _ => x
  have g := Measure.integral_comp_smul_of_nonneg volume (fun z : Tuple r => f (z + a))
    (y-x) (hR := (sub_pos.mpr h).le)
  rw [Module.finrank_pi,Fintype.card_fin,smul_eq_mul,integral_add_right_eq_self] at g
  change _ = _ * (∫ z : Tuple r, f ((y-x) • z + a))
  rw [g,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (sub_pos.mpr h).ne'),one_mul]

#print axioms inner_order
#print axioms stretch_integral
end Extraction
