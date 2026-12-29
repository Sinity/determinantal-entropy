import BiasedFourier

/-! Conditional survival comparison and product moment for Boolean tests. -/
namespace SpectralVoid
open Lean.Grind OrderedRing Field.IsOrdered
set_option linter.unusedSectionVars false

variable {E I Ω R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable [DecidableEq E] (p : E → R)

def Increasing (f : Bits E → Bool) :=
  ∀ x y, (∀ e, x e = true → y e = true) → f x = true → f y = true

def ind (f : Bits E → Bool) (x : Bits E) : R := bit (f x)

def mean (a : List E) (f : Bits E → Bool) := draw p a (ind f)

structure Test (a : List E) (f : Bits E → Bool) : Prop where
  nodup : a.Nodup
  localTest : On a f
  up : Increasing f
  proper : mean p a f ≠ 1

/-- All closed has positive mass when no coordinate has bias one. -/
theorem draw_lt_one (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (a : List E) (g : Bits E → R) (hu : ∀ x, g x ≤ 1) (hz : g (fun _ => false) < 1) :
    draw p a g < 1 := by
  induction a generalizing g with
  | nil => exact hz
  | cons e a ih =>
    have h : put (fun _ => false) e false = fun _ => false := by funext; simp [put]
    have h₀ := ih (fun x => g (put x e false)) (fun _ => hu _) (by rwa [h])
    have hb : Bias p := fun i => ⟨(hp i).1,Std.le_of_lt (hp i).2⟩
    have h₁ := draw_mono p hb a (f := fun x => g (put x e true)) (g := fun _ => 1)
      (fun _ => hu _)
    rw [draw_const] at h₁
    obtain ⟨hl,hr⟩ := hp e
    have := mul_lt_mul_of_pos_left h₀ (show 0 < 1-p e by grind)
    have := mul_le_mul_of_nonneg_left h₁ hl
    rw [draw]
    unfold coin
    grind

theorem test_of_reject (hp : ∀ e, 0 ≤ p e ∧ p e < 1) {a : List E} {f : Bits E → Bool}
    (ha : a.Nodup) (hf : On a f) (hu : Increasing f) (hr : ∃ x, f x = false) :
    Test p a f := by
  obtain ⟨x,hx⟩ := hr
  have hz : f (fun _ => false) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have := hu _ x (by simp) h
    simp [hx] at this
  refine ⟨ha,hf,hu,Std.ne_of_lt (draw_lt_one p hp a (ind f) ?_ ?_)⟩
  · intro y; unfold ind bit; split <;> grind
  · simp only [ind, bit, hz, Bool.false_eq_true, ↓reduceIte]; grind

def eraseBits (D x : Bits E) := splice D x (fun _ => false)

theorem survives_post {a : List E} {f : Bits E → Bool} (hu : Increasing f)
    {D x : Bits E} (h : f (eraseBits D x) = true) :
    post p a D (ind f) x = 1 := by
  have hs (y : Bits E) : f (splice D x y) = true := by
    apply hu _ _ _ h
    intro e
    cases he : D e <;> simp [eraseBits, splice, he]
  unfold post
  simp only [ind, hs, bit, ↓reduceIte, draw_const]

def score (a : List E) (f : Bits E → Bool) (D x : Bits E) :=
  (post p a D (ind f) x - mean p a f)^2 / (1 - mean p a f)^2

def weight (a : List E) (f : Bits E → Bool) (s : List E) :=
  nonemptyEnergy p a (ind f) s / (1 - mean p a f)^2

theorem score_nonneg (a : List E) (f : Bits E → Bool) (D x : Bits E) :
    0 ≤ score p a f D x := by
  unfold score
  rw [Field.div_eq_mul_inv]
  exact mul_nonneg sq_nonneg (inv_nonneg_iff.mpr sq_nonneg)

theorem weight_nonneg (hp : Bias p) (a : List E) (f : Bits E → Bool) (s : List E) :
    0 ≤ weight p a f s := by
  unfold weight
  rw [Field.div_eq_mul_inv]
  refine mul_nonneg ?_ (inv_nonneg_iff.mpr sq_nonneg)
  unfold nonemptyEnergy
  split
  · exact Std.le_refl _
  · exact energy_nonneg p hp _ _ _

theorem score_one {a : List E} {f : Bits E → Bool} (hf : Test p a f)
    {D x : Bits E} (h : f (eraseBits D x) = true) : score p a f D x = 1 := by
  unfold score
  rw [survives_post p hf.up h, Field.div_eq_mul_inv]
  apply Field.mul_inv_cancel
  have hn := hf.proper
  have h' : 1 - mean p a f ≠ 0 := by grind
  have := Field.mul_inv_cancel h'
  grind

theorem score_local {a : List E} {f : Bits E → Bool} (hf : On a f) (D : Bits E) :
    On a (score p a f D) := by
  intro x y he
  have hi : On a (ind f : Bits E → R) := by
    intro u v huv
    unfold ind
    rw [hf u v huv]
  unfold score
  rw [post_agree p hi D x y (fun e h _ => he e h)]

theorem subsets_div (a : List E) (f g : List E → R) (c : R) :
    subsets a (fun s => f s / c * g s) = subsets a (fun s => f s * g s) / c := by
  simp only [Field.div_eq_mul_inv]
  rw [← subsets_mul]
  apply subsets_congr
  intros
  grind

theorem score_moment {a : List E} (ha : a.Nodup) (f : Bits E → Bool) (D : Bits E) :
    draw p a (score p a f D) = subsets a (fun s => weight p a f s * miss D s) := by
  unfold score weight mean
  rw [subsets_div]
  simp only [Field.div_eq_mul_inv, draw_mul, resampling_identity p ha]

variable (F : I → List E) (l : List I) (f : I → Bits E → Bool)

/-- Probability all tests pass on the same erased configuration at fixed D. -/
def survival (D : Bits E) :=
  draw p (l.flatMap F) (fun x => bit (l.all (fun i => f i (eraseBits D x))))

/-- Conditional expectation of the product of normalized squares at fixed D. -/
def moment (D : Bits E) :=
  draw p (l.flatMap F) (fun x => times l (fun i => score p (F i) (f i) D x))

theorem survival_le (hp : Bias p) (ht : ∀ i ∈ l, Test p (F i) (f i)) (D : Bits E) :
    survival p F l f D ≤ moment p F l f D := by
  apply draw_mono p hp
  intro x
  unfold bit
  split
  · rename_i h
    have h₁ := List.all_eq_true.mp h
    clear h
    induction l with
    | nil => exact Std.le_refl _
    | cons i l ih =>
      rw [List.forall_mem_cons] at ht h₁
      rw [times, score_one p ht.1 h₁.1, Semiring.one_mul]
      exact ih ht.2 h₁.2
  · rename_i h
    clear ht h
    induction l with
    | nil => exact zero_le_one
    | cons i l ih => exact mul_nonneg (score_nonneg p _ _ _ _) ih

theorem moment_eq {sep : E → E → Prop} (hl : Separated sep F l)
    (ht : ∀ i ∈ l, Test p (F i) (f i)) (D : Bits E) :
    moment p F l f D =
    times l (fun i => subsets (F i) (fun s => weight p (F i) (f i) s * miss D s)) := by
  unfold moment
  rw [draw_times p hl (fun i => score p (F i) (f i) D)
    (fun i hi => score_local p (ht i hi).localTest D)]
  exact times_congr fun i hi => score_moment p (ht i hi).nodup _ _

/-- Both inequalities of (S), including endpoint biases with proper tests.
No root extraction or spectral hypotheses. Set q = 1-d. -/
theorem simultaneous {μ : List (Ω × R)} {D : Ω → Bits E} {sep : E → E → Prop} {q : R}
    (law : Law μ) (hv : Void μ D sep q) (hl : Separated sep F l)
    (hp : Bias p) (ht : ∀ i ∈ l, Test p (F i) (f i)) :
    avg μ (fun z => survival p F l f (D z)) ≤ avg μ (fun z => moment p F l f (D z)) ∧
    avg μ (fun z => moment p F l f (D z)) ≤
      times l (fun i => subsets (F i) (fun s =>
        nonemptyEnergy p (F i) (ind (f i)) s * q ^ nu sep s) / (1 - mean p (F i) (f i))^2) := by
  have h := simultaneous_of_moments (w := fun i => weight p (F i) (f i))
    law hv hl (fun _ _ _ _ => weight_nonneg p hp _ _ _)
    (fun z => survival p F l f (D z)) (fun z => moment p F l f (D z))
    (fun z => survival_le p F l f hp ht (D z)) (fun z => moment_eq p F l f hl ht (D z))
  simpa only [weight, subsets_div] using h

end SpectralVoid
