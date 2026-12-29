import ReadProduct.Domination
import ReadProduct.Sharpness
import Overlap

/-! Consumer checks against the explicit laws. -/

namespace ReadChecks
open Finset ReadProduct

/-- Two blocks, overlapping and empty reads, arbitrary coin probabilities
including zero and one, and weights of 1/3 and 2/3. The displayed marginals
are products of the input parameters, computed separately in Overlap. -/
theorem overlapping (a : Bool → ℝ) (ha : ∀ b, 0 ≤ a b) (ha' : ∀ b, a b ≤ 1)
    (f : Finset (Finset Bool) → ℝ) (hf : Monotone f) :
    let bias := fun s : Finset Bool => (∏ b ∈ s, a b) ^ weight s
    (∑ x : Bool → Bool, (∏ b, coin (a b) (x b)) * f (observed x)) ≤
      ∑ t : Finset (Finset Bool), (∏ s, if s ∈ t then bias s else 1 - bias s) * f t := by
  refine weighted_domination (Ω := fun _ : Bool => Bool)
    (fun b => coin (a b)) (fun x => ∏ b, coin (a b) (x b)) ?_ ?_
    (fun b => coin_associated (ha b) (ha' b)) (fun _ => rfl)
    observed observed_mono id observed_reads weight ?_ (fun b => (local_weight b).le)
    (fun s => (∏ b ∈ s, a b) ^ weight s) ?_ f hf
  · intro b t
    cases t
    · exact sub_nonneg.mpr (ha' b)
    · exact ha b
  · intro b
    simp [coin]
  · intro s
    unfold weight
    split <;> norm_num
  · intro s
    rw [observed_marginal]

/-- Endpoints and k = 1. One nonreader block is allowed, and the sole
event is constantly false even on the zero-mass state. -/
theorem zero_mass (f : Finset Unit → ℝ) (hf : Monotone f) :
    (∑ x : Unit → Bool, coin 0 (x ()) * f ∅) ≤
      ∑ t : Finset Unit, (∏ i : Unit, if i ∈ t then (0 : ℝ) else 1 - 0) * f t := by
  refine read_k_domination (Ω := fun _ : Unit => Bool)
    (fun _ => coin 0) (fun x => coin 0 (x ())) ?_ ?_
    (fun _ => coin_associated le_rfl zero_le_one) ?_
    (fun _ => ∅) monotone_const (fun _ => ∅) (fun _ _ _ _ => Iff.rfl)
    1 Nat.one_pos ?_ (fun _ => 0) ?_ f hf
  · intro _ t
    cases t <;> simp [coin]
  · intro _
    simp [coin]
  · intro x
    simp
  · intro _
    simp
  · intro i
    simp

/-- The empty product still carries mass one. No events, arbitrary
constant test with either sign. -/
theorem empty (v : ℝ) :
    (∑ _x : Empty → Unit, (1 : ℝ) * v) ≤
      ∑ t : Finset Empty, (∏ i : Empty, if i ∈ t then (1 : ℝ) else 1 - 1) * v := by
  exact weighted_domination (Ω := fun _ : Empty => Unit)
    (fun _ _ => 1) (fun _ => 1) (fun b => nomatch b) (fun b => nomatch b)
    (fun b => nomatch b) (by intro x; simp)
    (fun _ => ∅) monotone_const (fun _ => ∅) (fun i => nomatch i)
    (fun _ => 1) (fun i => nomatch i) (fun b => nomatch b)
    (fun _ => 1) (fun i => nomatch i) (fun _ => v) monotone_const

end ReadChecks
