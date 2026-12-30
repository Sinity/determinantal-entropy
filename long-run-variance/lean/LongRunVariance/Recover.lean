import LongRunVariance.Plateau
import LongRunVariance.Payoff

noncomputable section
namespace LongRunVariance.Symbol
open Finset
variable {n : ℕ}

abbrev Source (n : ℕ) := Σ J : Mask n, Levels J

def markers {m : ℕ} (a : Fin m → Fin ((n+1)+1)) (i : Fin (n+1)) :=
  ∃ j, a j = i.castSucc

def recoverMask (y : Label n) (c : ChargeCode (n+1)) : Mask n := by
  classical
  exact fun i => if markers c.2.1 i then false else y.1.val i

def recoverSource (y : Label n) (c : ChargeCode (n+1)) : Source n := by
  classical
  exact ⟨recoverMask y c, fun i =>
    if h : i.val ∈ jumps y.1.val ∧ later y.1.val i.val then y.2 ⟨i.val,h⟩ else 0⟩

/-- Only marked positions are removed. A retained nonterminal jump
is still nonterminal in the image, so its original height survives. -/
theorem recover_exact (J : Mask n) (r : Levels J) (y : Label n) (c : ChargeCode (n+1))
    (old : ∀ i, J i = true → y.1.val i = true)
    (inserted : ∀ i, markers c.2.1 i ↔ y.1.val i = true ∧ J i = false)
    (kept : ∀ i : {i // i ∈ jumps J ∧ later J i},
      ∀ h : i.val ∈ jumps y.1.val ∧ later y.1.val i.val, y.2 ⟨i.val,h⟩ = r i) :
    recoverSource y c = ⟨J,r⟩ := by
  classical
  have eq : recoverMask y c = J := by
    funext i
    unfold recoverMask
    by_cases h : J i = true
    · simp [inserted,h,old i h]
    · have a := Bool.eq_false_iff.mpr h
      cases g : y.1.val i <;> simp [inserted,a,g]
  have sub : jumps J ⊆ jumps y.1.val := fun i h =>
    mem_filter.mpr ⟨mem_univ _,old i (mem_filter.mp h).2⟩
  subst J
  unfold recoverSource
  congr 1
  funext i
  obtain ⟨j,hj,hij⟩ := i.property.2
  have h := And.intro (sub i.property.1) (show later y.1.val i.val from ⟨j,sub hj,hij⟩)
  rw [dif_pos h]
  exact kept i h

theorem recovery_injective {X : Type} (src : X → Source n) (image : X → Label n)
    (code : X → ChargeCode (n+1))
    (recover : ∀ x, recoverSource (image x) (code x) = src x)
    (replay : ∀ x y, src x = src y → (code x).1 = (code y).1 →
      HEq (code x).2.2 (code y).2.2 → x = y) :
    Function.Injective (fun x => (image x,code x)) := by
  intro x y e
  have a : image x = image y := congrArg Prod.fst e
  have b : code x = code y := congrArg Prod.snd e
  apply replay
  · rw [← recover,← recover,a,b]
  · rw [b]
  · rw [b]

#print axioms recover_exact
#print axioms recovery_injective
end LongRunVariance.Symbol
