import LongRunVariance.Image
import LongRunVariance.Gain

namespace LongRunVariance.Symbol
noncomputable section
open Real Finset
variable {n : ℕ}

def align (i : Fin (n+1)) (u : ℝ) : ℤ := ⌊u-((i.val:ℝ)+1)/2+1/2⌋
def aligned (i : Fin (n+1)) (u : ℝ) := (doubled (align i u) i:ℝ)/2

lemma align_close (i : Fin (n+1)) (u : ℝ) : |aligned i u - u| ≤ 1 := by
  let x := u-((i.val:ℝ)+1)/2+1/2
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  unfold x at a b
  simp only [aligned,doubled,align,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one]
  rw [abs_le]
  constructor <;> linarith

def shiftLevel (T a u : ℝ) := u + (if 0 ≤ a then T else -T)

lemma align_active (i : Fin (n+1)) {T τ a : ℝ} (ht : 1 ≤ T) (ha : τ ≤ |a|) (u : ℝ) :
    let ε := aligned i (shiftLevel T a u) - u
    |ε| ≤ T+1 ∧ (T-1)*τ ≤ ε*a := by
  dsimp only
  have g : |aligned i (shiftLevel T a u) - u - (if 0 ≤ a then T else -T)| ≤ 1 := by
    rw [← sub_add_eq_sub_sub]
    exact align_close i _
  refine ⟨?_,active_gain ht ha g⟩
  have h := abs_le.mp g
  split at h <;> rw [abs_le] <;> constructor <;> linarith

lemma align_inactive (i : Fin (n+1)) {τ a : ℝ} (ha : |a| ≤ τ) (u : ℝ) :
    -τ ≤ (aligned i u - u)*a := inactive_gain ha (align_close i _)

#print axioms align_active
#print axioms align_inactive
end
end LongRunVariance.Symbol
