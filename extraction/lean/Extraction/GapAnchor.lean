import Extraction.OuterPositive

noncomputable section
namespace Extraction
open MeasureTheory Set
variable {k n : ℕ}

lemma place_surjective (e : Equiv.Perm (Fin (k+n))) (v : Tuple (k+n)) :
    ∃ (x : Tuple k) (z : Tuple n), place e x z = v := by
  let f := v ∘ e.symm
  refine ⟨f ∘ Fin.castAdd n,f ∘ Fin.natAdd k,?_⟩
  have q : Fin.append (f ∘ Fin.castAdd n) (f ∘ Fin.natAdd k) = f := by
    funext j
    induction j using Fin.addCases <;> simp
  rw [place,q]
  funext i
  simp [f]

lemma place_left (e : Equiv.Perm (Fin (k+n))) (z : Tuple n) :
    Continuous (fun x : Tuple k => place e x z) := by
  apply continuous_pi
  intro i
  simp only [place,Function.comp_apply]
  generalize e i = j
  induction j using Fin.addCases
  · simp only [Fin.append_left]; exact continuous_apply _
  · simp only [Fin.append_right]; exact continuous_const

theorem gap_anchors {J : Set ℝ} (o : IsOpen J) (p : J.Nonempty)
    (e : Equiv.Perm (Fin (k+n))) (d m : ℕ) :
    ∃ (t : ℝ) (z : Tuple n) (good : Set (Tuple k)), t ∈ J ∧ volume good ≠ 0 ∧
      ∀ a ∈ good, Fits d (fun _ : Fin m => t) (place e a z) ∧ place e a z ∈ pack (k+n) J := by
  letI := open_no_max o
  obtain ⟨v,hv,_⟩ := Nat.exists_strictMono' (⟨p.choose,p.choose_spec⟩ : J)
  let t := (v d).val
  let f (i : Fin (k+n)) := if i.val < d then i.val else i.val+1
  let y (i : Fin (k+n)) := (v (f i)).val
  have inc : StrictMono y := by
    intro i j h
    apply hv
    unfold f
    split_ifs <;> omega
  have fit : Fits d (fun _ : Fin m => t) y := by
    refine ⟨inc,fun _ j => ?_⟩
    split
    · apply hv
      unfold f
      split <;> omega
    · apply hv
      unfold f
      split <;> omega
  obtain ⟨x,z,hz⟩ := place_surjective e y
  let A := {b : Tuple (k+n) | Fits d (fun _ : Fin m => t) b} ∩ pack (k+n) J
  have op := ((fits_open d (fun _ : Fin m => t) (k+n)).inter (pack_open (k+n) o)).preimage
    (place_left e z)
  have ex : ((fun a => place e a z) ⁻¹' A).Nonempty :=
    ⟨x,show place e x z ∈ A by rw [hz]; exact ⟨fit,inc,fun i => (v (f i)).property⟩⟩
  exact ⟨t,z,_,(v d).property,op.measure_ne_zero volume ex,fun _ h => h⟩

#print axioms gap_anchors
end Extraction
