import LongRunVariance.RunCounts
import LongRunVariance.CutPath

namespace LongRunVariance.Symbol
noncomputable section
variable {τ : ℝ} {n : ℕ}

lemma runs_valid (rs : List (CutRun τ)) :
    List.Forall₂ (Run.valid τ) (rs.map CutRun.run) (rs.map CutRun.pieces) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih => exact .cons r.traversal ih

lemma runs_inj {rs ss : List (CutRun τ)} (runs : rs.map CutRun.run = ss.map CutRun.run)
    (delta : allDeltas rs = allDeltas ss) : rs = ss := by
  have g := runs_valid rs
  rw [runs] at g
  have e := replay_runs g (runs_valid ss) delta
  clear g delta
  induction rs generalizing ss with
  | nil => simpa using runs.symm
  | cons r rs ih =>
    cases ss with
    | nil => simp at runs
    | cons s ss =>
      simp only [List.map_cons,List.cons.injEq] at runs e
      have t := ih runs.2 e.2
      have h : r = s := by
        cases r
        cases s
        simp_all
      rw [h,t]

/-- A group consists of its old mask and heights plus the cuts and
displacements. The source alone determines which runs are bad. -/
structure CutGroup (τ : ℝ) (n : ℕ) (select : Source n → List Run) where
  src : Source n
  cuts : List (CutRun τ)
  nonempty : cuts ≠ []
  selected : cuts.map CutRun.run = select src

variable {select : Source n → List Run}

lemma CutGroup.unique {x y : CutGroup τ n select} (src : x.src = y.src)
    (ds : allDeltas x.cuts = allDeltas y.cuts) : x = y := by
  have e := runs_inj (x.selected.trans ((congrArg select src).trans y.selected.symm)) ds
  cases x
  cases y
  simp_all

theorem group_injection (ht : 0 < τ) (image : CutGroup τ n select → Label n)
    (added : CutGroup τ n select → List (Fin (n+1)))
    (count : ∀ x, (added x).length ≤ (allDeltas x.cuts).length+1)
    (old : ∀ (x : CutGroup τ n select) i, x.src.1 i = true → (image x).1.val i = true)
    (add : ∀ x i, i ∈ added x ↔ (image x).1.val i = true ∧ x.src.1 i = false)
    (keep : ∀ x : CutGroup τ n select, ∀ i : {i // i ∈ jumps x.src.1 ∧ later x.src.1 i},
      ∀ h : i.val ∈ jumps (image x).1.val ∧ later (image x).1.val i.val,
      (image x).2 ⟨i.val,h⟩ = x.src.2 i) :
    Function.Injective (fun x => (image x,
      (packCuts ht x.cuts x.nonempty (added x) (count x)).pack)) := by
  exact encoded_injection CutGroup.src image
    (fun x => packCuts ht x.cuts x.nonempty (added x) (count x))
    (fun x => Changes.recover (packCuts ht x.cuts x.nonempty (added x) (count x)) x.src (image x) (old x) (add x) (keep x))
    (fun _ _ => CutGroup.unique)

#print axioms group_injection
end
end LongRunVariance.Symbol
