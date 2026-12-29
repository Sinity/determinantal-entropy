import Deletion

/-! Boundary checks and a sharp second inequality with dependent deletions. -/
namespace SpectralVoid.Checks
open Lean.Grind OrderedRing
set_option linter.unusedSectionVars false

variable {E I Ω R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] [DecidableEq E]

theorem nu_empty (sep : E → E → Prop) : nu sep [] = 0 := by
  exact Nat.eq_zero_of_le_zero (pack_spec sep []).1.length_le

theorem nu_single (sep : E → E → Prop) (e : E) : nu sep [e] = 1 := by
  have h := pack_spec sep [e]
  exact Nat.le_antisymm h.1.length_le (h.2.2 [e] (.refl _) (List.pairwise_singleton _ e))

theorem empty_family (p : E → R) (F : I → List E) (f : I → Bits E → Bool)
    {μ : List (Ω × R)} (law : Law μ) (D : Ω → Bits E) :
    avg μ (fun z => survival p F [] f (D z)) = 1 ∧
    avg μ (fun z => moment p F [] f (D z)) = 1 := ⟨law.norm, law.norm⟩

theorem delete_all (p : E → R) (l : List E) (f : Bits E → R) (x : Bits E) :
    post p l (fun _ => true) f x = draw p l f := rfl

theorem delete_none (p : E → R) (l : List E) (f : Bits E → R) (x : Bits E) :
    post p l (fun _ => false) f x = f x := draw_const p l (f x)

theorem deterministic (p : E → R) (a : List E) (e : E) (f : Bits E → R)
    (h : p e = 0 ∨ p e = 1) : energy p a f [e] = 0 := by
  simp only [energy, volume, times, varBit]
  grind

/-- Two sites. Delete both with probability 3/4 and neither with probability 1/4. -/
def μ : List (Bool × Rat) := [(false,1/4), (true,3/4)]
def D (z : Bool) : Bits Bool := fun _ => z
def sep (_ _ : Bool) : Prop := True
def p (e : Bool) : Rat := if e then 1/4 else 1/3
def F (i : Bool) := [i]
def tests (i : Bool) (x : Bits Bool) := x i
def indices := [false,true]

theorem law : Law μ := by
  constructor
  · simp only [μ, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel
  · decide +kernel

theorem correlated_void : Void μ D sep (1/2) := by
  intro s hs
  cases s with
  | nil => decide +kernel
  | cons i s =>
    cases s with
    | nil => cases i <;> decide +kernel
    | cons j s =>
      cases s with
      | nil => cases i <;> cases j <;> decide +kernel
      | cons k s =>
        simp only [List.pairwise_cons, List.forall_mem_cons, Apart, sep] at hs
        cases i <;> cases j <;> cases k <;> simp_all

theorem check_two :
    avg μ (fun z => survival p F indices tests (D z)) = 1/48 ∧
    avg μ (fun z => moment p F indices tests (D z)) = 1/24 ∧
    times indices (fun i => subsets (F i) (fun s =>
      nonemptyEnergy p (F i) (ind (tests i)) s * ((1/2 : Rat) ^ nu sep s)) /
      (1 - mean p (F i) (tests i))^2) = 1/24 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [indices, F, times, subsets, nu_empty, nu_single]
  decide +kernel

theorem apply_two :
    avg μ (fun z => survival p F indices tests (D z)) ≤ (1/24 : Rat) := by
  have hp : ∀ e, 0 ≤ p e ∧ p e < 1 := by intro e; cases e <;> decide +kernel
  have ht (i : Bool) (_ : i ∈ indices) : Test p (F i) (tests i) := by
    apply test_of_reject p hp
    · simp [F]
    · exact fun x y h => h i (by simp [F])
    · exact fun x y h => h i
    · exact ⟨fun _ => false,rfl⟩
  have hl : Separated sep F indices := by
    simp [Separated, indices, Cross, F, Apart, sep]
  have hb : Bias p := fun e => ⟨(hp e).1,Std.le_of_lt (hp e).2⟩
  obtain ⟨h₁,h₂⟩ := simultaneous p F indices tests law correlated_void hl hb ht
  rw [check_two.2.2] at h₂
  exact Std.le_trans h₁ h₂

end SpectralVoid.Checks

open MergeCharge MergeCharge.Tree

namespace Regression

def single : Tree Unit Rat := leaf ()
def comb (b : Rat) : Tree Unit Rat := join () b (join () b single single) single

theorem boundaries :
    single.Valid 1 1 ∧ ¬single.Valid 0 1 ∧ ¬(comb 2).Valid 1 1 ∧
    ¬(comb 1).Valid 2 3 ∧ ¬(join () 2 (comb 3) single).Valid 1 5 := by
  simp only [comb, single, Valid]
  decide +kernel

theorem all_tied :
    (comb 1).Valid 1 1 ∧ (comb 1).mass 1 = 5 ∧
    (comb 1).sum (charge 1) 1 = 0 ∧
    (comb 1).prod (fun u d => u.trim 1 d ^ 2) 1 = 1 := by
  simp only [comb, single, Valid]
  decide +kernel

/-- Two mergers of length 2, root mass 7. Check both sides of the cap. -/
theorem repeated :
    (comb 2).Valid 1 5 ∧ (comb 2).mass 1 = 7 ∧
    (comb 2).sum (charge 1) 5 = 18 / 5 ∧
    (comb 2).prod (fun u d => u.trim 1 d ^ 2) 5 = 25 / 4 ∧
    (comb 2).prod (fun u d => u.trim 1 d ^ 2) 7 = 49 / 4 ∧
    (comb 2).prod (fun u d => u.trim 1 d ^ 2) 10 = 49 / 4 ∧
    (comb 2).prod (arm (fun x => 1 / x) 1) 5 = 1 / 20 ∧
    (comb 2).mergers (fun x => 1 / x) 1 = 1 / 4 := by
  simp only [comb, single, Valid]
  decide +kernel

theorem apply_four :
    (comb 2).prod (fun _ _ => 1 / 3) 5 ≤ (1 : Rat) ^ (comb 2).nodes *
      (ratio (fun x => 1 / x) 1 5 * (comb 2).mergers (fun x => 1 / x) 1) *
        4 ^ (comb 2).nodes := by
  apply product_four (fun x hx => div_pos (by decide) hx) repeated.1 (by decide)
  simp only [Estimates, Every, comb, single]
  decide +kernel

end Regression
