import LongRunVariance.SlotProducts
import LongRunVariance.JumpSteps

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Finset
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ}

def jumpAdjustment (T : ℝ) (r : ℤ) {j : JumpSlot J} (p : StepPair j) :=
  jumpRatio T r (displacement (oddSteps p.1)) (displacement (oddSteps p.2))

def stepAdjustment (A : ℤ → ℝ) (T : ℝ) (r : ℤ) (j : JumpSlot J) (p : StepPair j) :=
  ((∏ i, A (p.1 i))*(∏ i, A (p.2 i)))*jumpAdjustment T r (j := j) p

theorem step_split {T : ℝ} (ht : 1 ≤ T) (h : (jumps J).Nonempty)
    {A : ℤ → ℝ} (sa : ∀ i, A (-i-1) = A i) (η : ℝ) (v : compatible s) :
    (∏ i, component η A (broad T) (J i) (v.val i)) =
    (∏ i, component η (fun _ => 1) (halfBroad T) (J i) (rise J s (record J v) i)) *
    ∏ j : JumpSlot J, stepAdjustment A T (rise J s (record J v) j.val) j (readPair h v j) := by
  let a i := component η A (broad T) (J i) (v.val i)
  let b i := component η (fun _ => 1) (halfBroad T) (J i) (rise J s (record J v) i)
  have f (i : FreeSlot J) : a i.val = b i.val * A (readFree J v i) := by
    have m := i.property
    simp [jumps] at m
    simp [a,b,component,m,readFree]
  have g (j : JumpSlot J) : a j.val = b j.val *
      jumpAdjustment T (rise J s (record J v) j.val) (j := j) (readPair h v j) := by
    have m := (mem_filter.mp j.property).2
    simp only [a,b,component,m,ite_true,jumpAdjustment,jump_factor ht h v j,mul_assoc]
  rw [split_slots J a,split_slots J b]
  simp_rw [g,f,stepAdjustment]
  rw [prod_mul_distrib,prod_mul_distrib,free_product h _ sa]
  simp only [readPair,prod_mul_distrib]
  ac_rfl

#print axioms step_split
end
end LongRunVariance.Symbol.Propagation
