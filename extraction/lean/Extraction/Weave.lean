import Extraction.Canonical

noncomputable section
namespace Extraction
open List
variable {α β : Type} {m n : ℕ}

def weave : List Bool → List α → List α → List α
  | true :: I, x :: xs, zs => x :: weave I xs zs
  | false :: I, xs, z :: zs => z :: weave I xs zs
  | _, _, _ => []

lemma weave_map (f : α → β) (I : List Bool) (x z : List α) :
    (weave I x z).map f = weave I (x.map f) (z.map f) := by
  induction I generalizing x z with
  | nil => simp [weave]
  | cons b I h => cases b <;> cases x <;> cases z <;> simp [weave,h]

lemma weave_perm (I : List Bool) (x z : List α) (hx : x.length = I.count true)
    (hz : z.length = I.count false) : (weave I x z).Perm (x ++ z) := by
  induction I generalizing x z with
  | nil => simp at hx hz; simp [weave,hx,hz]
  | cons b I h =>
    cases b
    · cases z with
      | nil => simp at hz
      | cons t z =>
        simp at hx hz
        exact ((h x z hx hz).cons t).trans perm_middle.symm
    · cases x with
      | nil => simp at hx
      | cons t x =>
        simp at hx hz
        exact (h x z hx hz).cons t

lemma weave_fill (I : List Bool) (x z : List ℝ) (hx : x.length = I.count true)
    (hz : z.length = I.count false) : weave I x z = fill I x z := by
  induction I generalizing x z with
  | nil => rfl
  | cons b I h =>
    cases b
    · cases z <;> simp at hx hz
      simp [weave,fill,h _ _ hx hz]
    · cases x <;> simp at hx hz
      simp [weave,fill,h _ _ hx hz]

theorem rank_coordinates (I : List Bool) (hm : I.count true = m) (hn : I.count false = n) :
    ∃ e : Fin (m+n) ≃ Fin m ⊕ Fin n, ∀ (a : Tuple m) (z : Tuple n),
      fill I (ofFn a) (ofFn z) = ofFn (Sum.elim a z ∘ e) := by
  let L := weave I (ofFn (Sum.inl : Fin m → Fin m ⊕ Fin n)) (ofFn Sum.inr)
  have h : L.Perm (ofFn Sum.inl ++ ofFn Sum.inr) :=
    weave_perm I _ _ (by simp [hm]) (by simp [hn])
  have len : L.length = m+n := by simpa using h.length_eq
  let f (i : Fin (m+n)) := L.get (i.cast len.symm)
  have vf : ofFn f = L := by
    apply List.ext_getElem
    · simp [len]
    intro i hi hj
    simp [f]
  have onto : Function.Surjective f := by
    intro x
    apply List.mem_ofFn.mp
    rw [vf]
    apply h.mem_iff.mpr
    cases x <;> simp
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,by simp⟩
  refine ⟨Equiv.ofBijective f bij,fun a z => ?_⟩
  change _ = ofFn (Sum.elim a z ∘ f)
  rw [← List.map_ofFn,vf,← weave_fill _ _ _ (by simp [hm]) (by simp [hn])]
  simp [L,weave_map,Function.comp_def]

#print axioms rank_coordinates
end Extraction
