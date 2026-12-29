import Characters
import Survival

/-!
(S) in The cost of deleting bonds in planar percolation,
“Conditional resampling”. AI-assisted Lean formalization
with OpenAI Codex. The result uses only finite sums. For constant bias take
p and σ constant, with σ the standard deviation of one bit.
-/
namespace SpectralVoid
open Lean.Grind OrderedRing Field.IsOrdered
set_option linter.unusedSectionVars false

variable {E I Ω R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable [DecidableEq E] (p : E → R)

variable {F : I → List E} {l : List I} {f : I → Bits E → Bool}
  {μ : List (Ω × R)} {D : Ω → Bits E} {sep : E → E → Prop} {d : R}

/-- (S) with ordinary Fourier squares. A rejecting input suffices in place
of nonconstancy. For root-free weights and endpoint cases see simultaneous. -/
theorem simultaneous_fourier (σ : E → R)
    (hp : ∀ e, 0 ≤ p e ∧ p e < 1) (hσ : ∀ e, σ e ^ 2 = p e * (1 - p e))
    (law : Law μ) (hv : Void μ D sep (1 - d)) (hl : Separated sep F l)
    (hF : ∀ i ∈ l, (F i).Nodup) (hf : ∀ i ∈ l, On (F i) (f i))
    (hu : ∀ i ∈ l, Increasing (f i)) (hr : ∀ i ∈ l, ∃ x, f i x = false) :
    avg μ (fun z => survival p F l f (D z)) ≤ avg μ (fun z => moment p F l f (D z)) ∧
    avg μ (fun z => moment p F l f (D z)) ≤
      times l (fun i => subsets (F i) (fun s =>
        (if s = [] then 0 else hat p σ (F i) (ind (f i)) s ^ 2) * (1 - d) ^ nu sep s) /
        (1 - mean p (F i) (f i))^2) := by
  have hb : Bias p := fun e => ⟨(hp e).1,Std.le_of_lt (hp e).2⟩
  have ht := fun i hi => test_of_reject p hp (hF i hi) (hf i hi) (hu i hi) (hr i hi)
  obtain ⟨h₁,h₂⟩ := simultaneous p F l f law hv hl hb ht
  refine ⟨h₁, Std.le_trans h₂ (Std.le_of_eq ?_)⟩
  apply times_congr
  intro i hi
  congr 1
  apply subsets_congr
  intro s hs
  rw [hat_sq p σ hσ (hF i hi) hs]
  rfl

/-- The global list used by survival and moment enumerates the union once. -/
theorem union_nodup (hl : Separated sep F l) (hF : ∀ i ∈ l, (F i).Nodup) :
    (l.flatMap F).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [Separated, List.pairwise_cons] at hl
    rw [List.forall_mem_cons] at hF
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hF.1, ih hl.2 hF.2, ?_⟩
    intro e he b hb
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hb
    exact (hl.1 j hj e he b h).1

theorem sub_union (F : I → List E) {i : I} (hi : i ∈ l) : (F i).Sublist (l.flatMap F) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp hi with rfl | h
    · exact List.sublist_append_left _ _
    · exact (ih h).trans (List.sublist_append_right _ _)

/-- The marginal on a sublist is the product on that sublist. -/
theorem draw_local {a b : List E} (hb : b.Nodup) (ha : a.Sublist b) {g : Bits E → R}
    (hg : On a g) : draw p b g = draw p a g := by
  induction ha generalizing g with
  | slnil => rfl
  | @cons a b e ha ih =>
    rw [List.nodup_cons] at hb
    have free (x : Bits E) (v : Bool) : g (put x e v) = g x := by
      apply hg
      intro i hi
      have hn : i ≠ e := by intro h; subst i; exact hb.1 (ha.subset hi)
      simp [put, hn]
    rw [draw]
    simp only [free, ih hb.2 hg, coin]
    grind
  | @cons_cons a b e ha ih =>
    rw [List.nodup_cons] at hb
    have hh (v : Bool) : On a (fun x => g (put x e v)) := by
      intro x y he
      apply hg
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · simp [put]
      · simp [put, he i h]
    rw [draw, draw, ih hb.2 (hh false), ih hb.2 (hh true)]

theorem post_local {a b : List E} (hb : b.Nodup) (ha : a.Sublist b)
    {g : Bits E → R} (hg : On a g) (δ x : Bits E) :
    post p b δ g x = post p a δ g x := by
  apply draw_local p hb ha
  intro y y' hy
  apply hg
  intro e he
  simp [splice, hy e he]

/-- At each test, the local posterior agrees with the joint conditional mean
against *every* weight observable from the deletion mask and all exposed bits.
No conditioning on a positive-probability atom is necessary. -/
theorem joint_conditional (μ : List (Ω × R)) (D : Ω → Bits E)
    (hl : Separated sep F l) (hF : ∀ j ∈ l, (F j).Nodup)
    {i : I} (hi : i ∈ l) {g : Bits E → R} (hg : On (F i) g)
    (w : Bits E → Bits E → R)
    (hw : ∀ δ x y, (∀ e ∈ l.flatMap F, δ e = false → x e = y e) → w δ x = w δ y) :
    avg μ (fun z => draw p (l.flatMap F)
      (fun x => w (D z) x * post p (F i) (D z) g x)) =
    avg μ (fun z => draw p (l.flatMap F) (fun x => w (D z) x * g x)) := by
  congr 1
  funext z
  simp only [← post_local p (union_nodup hl hF) (sub_union F hi) hg]
  exact conditional p _ (D z) g _ (hw (D z))

end SpectralVoid
