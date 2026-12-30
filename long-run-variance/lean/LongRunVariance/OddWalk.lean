import LongRunVariance.WalkSum
import LongRunVariance.Kernel

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Finset
variable {n : ℕ}

def embedOdd (v : ℤ) := 2*v+1
def onOdd (A : ℤ → ℝ) (i : ℤ) : ℂ :=
  if embedOdd (i/2) = i then A (i/2) else 0

lemma odd_eq (A : ℤ → ℝ) (i : ℤ) : onOdd A (embedOdd i) = (A i:ℂ) := by
  rw [onOdd,show embedOdd i/2 = i by unfold embedOdd; omega,if_pos rfl]

def embedWalk (s : Fin (n+1) → ℤ) (v : compatible s) (i : Fin (n+1)) :=
  embedOdd (v.val i)

lemma embed_inj (s : Fin (n+1) → ℤ) : Function.Injective (embedWalk s) := by
  intro v w h
  apply Subtype.ext
  funext i
  have g := congrFun h i
  unfold embedWalk embedOdd at g
  omega

lemma sum_odd (v : Fin (n+1) → ℤ) :
    (∑ i, embedOdd (v i)) = doubled (height v (Fin.last n)) (Fin.last n) := by
  simp only [embedOdd,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,doubled,height,partialSums,show Iic (Fin.last n) = univ by ext; simp [Fin.le_last],
    Fin.val_last,Nat.cast_add,Nat.cast_one]
  ring

lemma odd_support (ls : Fin (n+1) → Layer) (s : Fin (n+1) → ℤ)
    (h : ∀ i j, (ls i).kernel j ≠ 0 → embedOdd (j/2) = j) :
    Function.support (toEnd ls (ending s)) ⊆ Set.range (embedWalk s) := by
  intro v hv
  change toEnd ls (ending s) v ≠ 0 at hv
  unfold toEnd at hv
  split at hv
  · rename_i e
    let w (i) := v i / 2
    have eq (i) : embedOdd (w i) = v i := by
      apply h i
      intro hi
      apply hv
      apply prod_eq_zero (mem_univ i)
      rw [hi,zero_mul]
    have a := sum_odd w
    simp_rw [eq] at a
    unfold ending at e
    unfold doubled at a e
    have term : height w (Fin.last n) = s (Fin.last n) := by omega
    exact ⟨⟨w,term⟩,funext eq⟩
  · contradiction

theorem odd_walk (ls : Fin (n+1) → Layer) (s : Fin (n+1) → ℤ)
    (h : ∀ i j, (ls i).kernel j ≠ 0 → embedOdd (j/2) = j) :
    propagate (pointMass 0) (List.ofFn ls) (ending s) =
      ∑' v : compatible s, walk ls (embedWalk s v) := by
  rw [propagate_eq,← (embed_inj s).tsum_eq (odd_support ls s h)]
  apply tsum_congr
  intro v
  have e : (∑ i, embedWalk s v i) = ending s := by
    unfold embedWalk ending
    rw [sum_odd,v.property]
  exact if_pos e

#print axioms odd_walk
end
end LongRunVariance.Symbol.Propagation
