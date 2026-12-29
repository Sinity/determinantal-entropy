import Std

/-! Simultaneous void estimate for nonnegative spectral masses.
Sinity, with OpenAI Codex (AI-assisted formalization). -/
namespace SpectralVoid
open Lean.Grind OrderedRing Field.IsOrdered
set_option linter.unusedSectionVars false

variable {E I Ω R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- Finite weighted sum. Repeated atoms and zero weights are allowed. -/
def avg : List (Ω × R) → (Ω → R) → R
  | [], _ => 0
  | (x,w) :: t, g => w * g x + avg t g

structure Law (μ : List (Ω × R)) : Prop where
  pos : ∀ a ∈ μ, 0 ≤ a.2
  norm : avg μ (fun _ => 1) = 1

theorem avg_mono {μ : List (Ω × R)} (hp : ∀ a ∈ μ, 0 ≤ a.2)
    {f g : Ω → R} (h : ∀ x, f x ≤ g x) : avg μ f ≤ avg μ g := by
  induction μ with
  | nil => exact Std.le_refl _
  | cons a t ih =>
    obtain ⟨x,w⟩ := a
    rw [List.forall_mem_cons] at hp
    have := mul_le_mul_of_nonneg_left (h x) hp.1
    have := ih hp.2
    simp only [avg]
    grind

def times : List I → (I → R) → R
  | [], _ => 1
  | i :: l, g => g i * times l g

/-- Each support is enumerated once when the edge list is duplicate-free. -/
def subsets : List E → (List E → R) → R
  | [], g => g []
  | e :: l, g => subsets l g + subsets l (fun s => g (e :: s))

theorem subsets_congr (l : List E) {f g : List E → R}
    (h : ∀ s, s.Sublist l → f s = g s) : subsets l f = subsets l g := by
  induction l generalizing f g with
  | nil => exact h [] (.refl _)
  | cons e l ih =>
    simp only [subsets]
    rw [ih (f := f) (g := g) (fun s hs => h s (hs.cons e)),
        ih (f := fun s => f (e :: s)) (g := fun s => g (e :: s))
          (fun s hs => h _ (hs.cons_cons e))]

theorem subsets_mono (l : List E) {f g : List E → R}
    (h : ∀ s, s.Sublist l → f s ≤ g s) : subsets l f ≤ subsets l g := by
  induction l generalizing f g with
  | nil => exact h [] (.refl _)
  | cons e l ih =>
    have h₀ := ih (f := f) (g := g) (fun s hs => h s (hs.cons e))
    have h₁ := ih (f := fun s => f (e :: s)) (g := fun s => g (e :: s))
      (fun s hs => h _ (hs.cons_cons e))
    simp only [subsets]
    grind

theorem subsets_mul (l : List E) (g : List E → R) (a : R) :
    subsets l (fun s => g s * a) = subsets l g * a := by
  induction l generalizing g with
  | nil => rfl
  | cons e l ih =>
    simp only [subsets, ih g, ih (fun s => g (e :: s))]
    grind

theorem subsets_add (l : List E) (f g : List E → R) :
    subsets l (fun s => f s + g s) = subsets l f + subsets l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons e l ih =>
    simp only [subsets, ih]
    grind

/-- Avoidance of an ordinary finite support. -/
def miss (D : E → Bool) (s : List E) : R := if s.any D then 0 else 1

theorem miss_append (D : E → Bool) (s t : List E) :
    miss D (s ++ t) = (miss D s : R) * miss D t := by
  unfold miss
  rw [List.any_append]
  cases s.any D <;> cases t.any D <;> simp <;> grind

/-- Use a symmetric separation relation for unordered sets. -/
def Apart (sep : E → E → Prop) (e f : E) := e ≠ f ∧ sep e f

def Void (μ : List (Ω × R)) (D : Ω → E → Bool) (sep : E → E → Prop) (q : R) :=
  ∀ s : List E, s.Pairwise (Apart sep) → avg μ (fun x => miss (D x) s) ≤ q ^ s.length

theorem exists_pack (sep : E → E → Prop) (s : List E) :
    ∃ t : List E, t.Sublist s ∧ t.Pairwise (Apart sep) ∧
      ∀ u : List E, u.Sublist s → u.Pairwise (Apart sep) → u.length ≤ t.length := by
  suffices h : ∀ n : Nat, ∃ t : List E, t.Sublist s ∧ t.Pairwise (Apart sep) ∧
      ∀ u : List E, u.Sublist s → u.Pairwise (Apart sep) → u.length ≤ n → u.length ≤ t.length by
    obtain ⟨t,ht,ha,hm⟩ := h s.length
    exact ⟨t,ht,ha,fun u hu hp => hm u hu hp hu.length_le⟩
  intro n
  induction n with
  | zero => exact ⟨[],List.nil_sublist _, by simp, fun u _ _ h => h⟩
  | succ n ih =>
    by_cases h : ∃ t : List E, t.Sublist s ∧ t.Pairwise (Apart sep) ∧ t.length = n + 1
    · obtain ⟨t,ht,ha,he⟩ := h
      exact ⟨t,ht,ha,fun u _ _ hl => by omega⟩
    obtain ⟨t,ht,ha,hm⟩ := ih
    refine ⟨t,ht,ha,fun u hu hp hl => hm u hu hp ?_⟩
    have hn : u.length ≠ n + 1 := fun he => h ⟨u,hu,hp,he⟩
    omega

noncomputable def pack (sep : E → E → Prop) (s : List E) :=
  Classical.choose (exists_pack sep s)

noncomputable def nu (sep : E → E → Prop) (s : List E) := (pack sep s).length

theorem pack_spec (sep : E → E → Prop) (s : List E) :
    (pack sep s).Sublist s ∧ (pack sep s).Pairwise (Apart sep) ∧
      ∀ u : List E, u.Sublist s → u.Pairwise (Apart sep) → u.length ≤ nu sep s :=
  Classical.choose_spec (exists_pack sep s)

def Cross (sep : E → E → Prop) (a b : List E) :=
  ∀ e ∈ a, ∀ f ∈ b, Apart sep e f

def Separated (sep : E → E → Prop) (F : I → List E) (l : List I) :=
  l.Pairwise fun i j => Cross sep (F i) (F j)

theorem subsets_scale (l : List E) (g : List E → R) (a : R) :
    subsets l (fun s => a * g s) = a * subsets l g := by
  induction l generalizing g with
  | nil => rfl
  | cons e l ih =>
    simp only [subsets, ih g, ih (fun s => g (e :: s))]
    grind

theorem avg_subsets (μ : List (Ω × R)) (l : List E) (f : Ω → List E → R) :
    avg μ (fun x => subsets l (f x)) = subsets l (fun s => avg μ (fun x => f x s)) := by
  induction μ with
  | nil =>
    simp only [avg]
    induction l with
    | nil => rfl
    | cons e l ih => simp only [subsets, ← ih]; grind
  | cons a t ih =>
    cases a
    simp only [avg, subsets_add, subsets_scale, ih]

theorem avg_scale (μ : List (Ω × R)) (f : Ω → R) (a : R) :
    avg μ (fun x => a * f x) = a * avg μ f := by
  induction μ with
  | nil => simp only [avg]; grind
  | cons b t ih => cases b; simp only [avg, ih]; grind

variable {μ : List (Ω × R)} {D : Ω → E → Bool} {sep : E → E → Prop} {q : R}
  {F : I → List E} {l : List I} {w : I → List E → R}

/-- The chosen separated sublist b is carried along with all accumulated supports a. -/
theorem product_aux (law : Law μ) (hv : Void μ D sep q) (hl : Separated sep F l)
    (hw : ∀ i ∈ l, ∀ s : List E, s.Sublist (F i) → 0 ≤ w i s)
    (a b : List E) (hb : b ⊆ a) (hp : b.Pairwise (Apart sep))
    (hc : ∀ i ∈ l, Cross sep b (F i)) :
    avg μ (fun x => miss (D x) a *
      times l (fun i => subsets (F i) (fun s => w i s * miss (D x) s))) ≤
    q ^ b.length * times l (fun i => subsets (F i) (fun s => w i s * q ^ nu sep s)) := by
  induction l generalizing a b with
  | nil =>
    simp only [times, Semiring.mul_one]
    apply Std.le_trans _ (hv b hp)
    apply avg_mono law.pos
    intro x
    unfold miss
    by_cases h : a.any (D x) = true
    · simp only [h, ↓reduceIte]; split <;> grind
    have ha := List.any_eq_false.mp (Bool.eq_false_iff.mpr h)
    have h' := List.any_eq_false.mpr (fun e he => ha e (hb he) : ∀ e ∈ b, ¬ D x e = true)
    simp only [h, h', Bool.false_eq_true, ↓reduceIte]
    exact Std.le_refl _
  | cons i l ih =>
    rw [Separated, List.pairwise_cons] at hl
    rw [List.forall_mem_cons] at hc hw
    let T := fun x => times l (fun j => subsets (F j) (fun s => w j s * miss (D x) s))
    let U := times l (fun j => subsets (F j) (fun s => w j s * q ^ nu sep s))
    let L := fun x s => w i s * (miss (D x) (a ++ s) * T x)
    have hL (x : Ω) : miss (D x) a *
        (subsets (F i) (fun s => w i s * miss (D x) s) * T x) = subsets (F i) (L x) := by
      calc
        _ = subsets (F i) (fun s => w i s * miss (D x) s) * (miss (D x) a * T x) := by grind
        _ = _ := by
          rw [← subsets_mul]
          apply subsets_congr
          intro s _
          unfold L
          rw [miss_append]
          grind
    change avg μ (fun x => miss (D x) a *
      (subsets (F i) (fun s => w i s * miss (D x) s) * T x)) ≤
      q ^ b.length * (subsets (F i) (fun s => w i s * q ^ nu sep s) * U)
    simp only [hL]
    rw [avg_subsets, ← subsets_mul, ← subsets_scale]
    apply subsets_mono
    intro s hs
    obtain ⟨hs',hp',_⟩ := pack_spec sep s
    have ht : pack sep s ⊆ F i := hs'.subset.trans hs.subset
    have hpp := List.pairwise_append.mpr
      ⟨hp,hp',fun e he f hf => hc.1 e he f (ht hf)⟩
    have hsub : b ++ pack sep s ⊆ a ++ s := by
      intro e he
      exact List.mem_append.mpr ((List.mem_append.mp he).imp (@hb e) (fun h => hs'.subset h))
    have hcross : ∀ j ∈ l, Cross sep (b ++ pack sep s) (F j) := by
      intro j hj e he f hf
      rcases List.mem_append.mp he with h|h
      · exact hc.2 j hj e h f hf
      · exact hl.1 j hj e (ht h) f hf
    have hstep := ih hl.2 hw.2 _ _ hsub hpp hcross
    rw [List.length_append, Semiring.pow_add] at hstep
    change avg μ (fun x => w i s * (miss (D x) (a ++ s) * T x)) ≤ _
    rw [avg_scale]
    apply Std.le_trans (mul_le_mul_of_nonneg_left hstep (hw.1 s hs))
    change w i s * (q ^ b.length * q ^ nu sep s * U) ≤ _
    grind

/-- Only joint void probabilities are used. The supports selected within each
factor need not be separated. The factors' ambient edge lists must be. -/
theorem void_product (law : Law μ) (hv : Void μ D sep q) (hl : Separated sep F l)
    (hw : ∀ i ∈ l, ∀ s : List E, s.Sublist (F i) → 0 ≤ w i s) :
    avg μ (fun x => times l (fun i => subsets (F i) (fun s => w i s * miss (D x) s))) ≤
    times l (fun i => subsets (F i) (fun s => w i s * q ^ nu sep s)) := by
  have h := product_aux law hv hl hw [] [] (.refl _) (by simp) (by simp [Cross])
  simpa only [miss, List.any_nil, Bool.false_eq_true, ↓reduceIte, Semiring.one_mul,
    List.length_nil, Semiring.pow_zero] using h

/-- Interface for a different product space or spectral decomposition. Supply
the first comparison and the fixed-deletion second moment of the product. -/
theorem simultaneous_of_moments (law : Law μ) (hv : Void μ D sep q)
    (hl : Separated sep F l)
    (hw : ∀ i ∈ l, ∀ s : List E, s.Sublist (F i) → 0 ≤ w i s)
    (survive moment : Ω → R)
    (hs : ∀ x, survive x ≤ moment x)
    (hm : ∀ x, moment x =
      times l (fun i => subsets (F i) (fun s => w i s * miss (D x) s))) :
    avg μ survive ≤ avg μ moment ∧
    avg μ moment ≤ times l (fun i => subsets (F i) (fun s => w i s * q ^ nu sep s)) := by
  refine ⟨avg_mono law.pos hs, ?_⟩
  rw [funext hm]
  exact void_product law hv hl hw

end SpectralVoid
