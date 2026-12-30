import LongRunVariance.CutSlots
import LongRunVariance.InteriorTest

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Finset
variable {τ : ℝ} {a : ℤ → ℕ → ℝ} {m : ℕ} {u : ℤ} {ps : List Piece}

def cutRead (h : Traversal τ a 0 m u ps) :
    (Fin m → ℤ) ≃ ∀ i : Fin ps.length, Fin (ps.get i).len → ℤ :=
  ((Equiv.ofBijective _ (cut_bijective h)).symm.arrowCongr (Equiv.refl ℤ)).trans
    (Equiv.piCurry (fun (i : Fin ps.length) (_ : Fin (ps.get i).len) => ℤ))

def increments (v : Fin m → ℤ) (i : ℕ) := if h : i < m then embedOdd (v ⟨i,h⟩) else 0
def pathAt (u : ℤ) (v : Fin m → ℤ) (i : ℕ) := u+∑ k ∈ range i, increments v k

lemma path_zero (u : ℤ) (v : Fin m → ℤ) : pathAt u v 0 = u := by simp [pathAt]

lemma path_end (u : ℤ) (v : Fin m → ℤ) : pathAt u v m = u+displacement (oddSteps v) := by
  rw [pathAt,← Fin.sum_univ_eq_sum_range]
  simp [increments,displacement,oddSteps]

lemma read_increment (h : Traversal τ a 0 m u ps) (v : Fin m → ℤ)
    (i : Fin ps.length) (k : Fin (ps.get i).len) :
    increments v ((ps.get i).start+k.val) = embedOdd (cutRead h v i k) := by
  have p := (cutSlot h ⟨i,k⟩).isLt
  rw [increments,dif_pos (show (ps.get i).start+k.val < m from p)]
  rfl

theorem read_delta (h : Traversal τ a 0 m u ps) (v : Fin m → ℤ) (i : Fin ps.length) :
    pathAt u v ((ps.get i).start+(ps.get i).len) - pathAt u v (ps.get i).start =
      displacement (oddSteps (cutRead h v i)) := by
  rw [pathAt,pathAt,sum_range_add,← add_assoc,add_sub_cancel_left,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun k _ => read_increment h v i k

#print axioms read_delta
end
end LongRunVariance.Symbol.Propagation
