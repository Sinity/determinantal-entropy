import LongRunVariance.GroupCode

namespace LongRunVariance.Symbol
noncomputable section
open Finset
variable {n : ℕ}

def inserted (x : Source n) (y : Label n) : Finset (Fin (n+1)) :=
  jumps y.1.val \ jumps x.1

lemma mem_inserted (x : Source n) (y : Label n) (i : Fin (n+1)) :
    i ∈ (inserted x y).toList ↔ y.1.val i = true ∧ x.1 i = false := by
  simp [inserted,jumps]

def Preserves (x : Source n) (y : Label n) : Prop :=
  (∀ i, x.1 i = true → y.1.val i = true) ∧
  (∀ i : {i // i ∈ jumps x.1 ∧ later x.1 i},
      ∀ h : i.val ∈ jumps y.1.val ∧ later y.1.val i.val, y.2 ⟨i.val,h⟩ = x.2 i)

variable {τ : ℝ} {select : Source n → List Run}

def encodeGroup (ht : 0 < τ) (x : CutGroup τ n select) (y : Label n)
    (h : (inserted x.src y).card ≤ (allDeltas x.cuts).length+1) :=
  packCuts ht x.cuts x.nonempty (inserted x.src y).toList (by simpa)

theorem group_recovered (ht : 0 < τ) (x : CutGroup τ n select) (y : Label n)
    (h : (inserted x.src y).card ≤ (allDeltas x.cuts).length+1) (p : Preserves x.src y) :
    recoverSource y (encodeGroup ht x y h).pack = x.src :=
  (encodeGroup ht x y h).recover x.src y p.1 (mem_inserted _ _) p.2

theorem encoded_groups {X : Type} (ht : 0 < τ) (group : X → CutGroup τ n select)
    (inj : Function.Injective group) (image : X → Label n)
    (h : ∀ i, (inserted (group i).src (image i)).card ≤ (allDeltas (group i).cuts).length+1)
    (p : ∀ i, Preserves (group i).src (image i)) :
    Function.Injective (fun i => (image i,(encodeGroup ht (group i) (image i) (h i)).pack)) := by
  refine encoded_injection (fun i => (group i).src) image
    (fun i => encodeGroup ht (group i) (image i) (h i))
    (fun i => group_recovered ht _ _ (h i) (p i)) ?_
  exact fun _ _ e g => inj (CutGroup.unique e g)

#print axioms encoded_groups
end
end LongRunVariance.Symbol
