import LongRunVariance.Padding

noncomputable section
namespace LongRunVariance.Symbol
variable {n : ℕ}

/-- The numbers of inserted steps and displacements may vary inside
a level of the code. Neither length needs a separate field. -/
structure Changes (n : ℕ) where
  extra : ℕ
  added : List (Fin (n+1))
  delta : List ℤ
  steps : added.length ≤ 3*(extra+1)
  pieces : delta.length ≤ 2*(extra+1)

def Changes.pack (c : Changes n) : ChargeCode (n+1) :=
  ⟨c.extra,places c.added c.steps,deltas c.delta c.pieces⟩

lemma Changes.unpack (c : Changes n) :
    (List.ofFn c.pack.2.2).filterMap readSlot = c.delta :=
  read_deltas c.delta c.pieces

lemma Changes.distance (c : Changes n) :
    distanceCode c.pack = (c.delta.map fun d : ℤ => |(d:ℝ)|/2).sum :=
  sum_deltas c.delta c.pieces

lemma Changes.recover (c : Changes n) (x : Source n) (y : Label n)
    (old : ∀ i, x.1 i = true → y.1.val i = true)
    (add : ∀ i, i ∈ c.added ↔ y.1.val i = true ∧ x.1 i = false)
    (keep : ∀ i : {i // i ∈ jumps x.1 ∧ later x.1 i},
      ∀ h : i.val ∈ jumps y.1.val ∧ later y.1.val i.val, y.2 ⟨i.val,h⟩ = x.2 i) :
    recoverSource y c.pack = x :=
  recover_exact x.1 x.2 y c.pack old (fun i => (place_marked _ c.steps i).trans (add i)) keep

theorem encoded_injection {X : Type} (src : X → Source n) (image : X → Label n)
    (changes : X → Changes n)
    (recover : ∀ x, recoverSource (image x) (changes x).pack = src x)
    (replay : ∀ x y, src x = src y → (changes x).delta = (changes y).delta → x = y) :
    Function.Injective (fun x => (image x,(changes x).pack)) := by
  intro x y e
  have a : image x = image y := congrArg Prod.fst e
  have b : (changes x).pack = (changes y).pack := congrArg Prod.snd e
  apply replay
  · rw [← recover,← recover,a,b]
  · rw [← Changes.unpack,← Changes.unpack (changes y),b]

#print axioms encoded_injection
#print axioms Changes.distance
end LongRunVariance.Symbol
