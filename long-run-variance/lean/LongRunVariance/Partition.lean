import LongRunVariance.RecordSum
import LongRunVariance.Plateau
import LongRunVariance.Payoff

noncomputable section
namespace LongRunVariance.Symbol
open Finset
variable {n : ℕ}

def actualWeight (η : ℝ) (A b p : ℤ → ℝ) (s : Fin (n+1) → ℤ) (y : Label n) :=
  contribution η A b p s y.1.val y.2

def emptyWeight (η : ℝ) (A b p : ℤ → ℝ) (s : Fin (n+1) → ℤ) :=
  ∑' v : compatible s, expanded η A b p s (fun _ => false) v

lemma actual_sum (η : ℝ) {A b p : ℤ → ℝ} (ha : Summable A) (hb : Summable b)
    (hp : Summable p) (s : Fin (n+1) → ℤ) : Summable (actualWeight η A b p s) := by
  classical
  apply Summable.of_abs
  apply (summable_sigma_of_nonneg fun y => abs_nonneg (actualWeight η A b p s y)).mpr
  exact ⟨fun J => ((expanded_sum η ha hb hp s J.val).hasSum.tsum_fiberwise
    (record J.val)).summable.abs,(hasSum_fintype _).summable⟩

theorem path_partition (η : ℝ) {A b p : ℤ → ℝ} (ha : Summable A) (hb : Summable b)
    (hp : Summable p) (s : Fin (n+1) → ℤ) :
    pathMass (mix η A b) p s = (∑' y, actualWeight η A b p s y) + emptyWeight η A b p s := by
  classical
  let f (J : Mask n) := ∑' v : compatible s, expanded η A b p s J v
  let S : Set (Mask n) := {J | (jumps J).Nonempty}
  have eq : Sᶜ = {fun _ => false} := by
    ext J
    change (¬ (jumps J).Nonempty) ↔ J = fun _ => false
    constructor
    · intro h
      funext i
      exact Bool.eq_false_iff.mpr fun e => h ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    · rintro rfl
      simp [jumps]
  rw [expand_path η ha hb hp]
  change ∑ J, f J = _
  rw [← (hasSum_fintype f).tsum_eq,← (hasSum_fintype f).summable.tsum_subtype_add_tsum_subtype_compl S,eq,
    (actual_sum η ha hb hp s).tsum_sigma]
  congr 1
  · apply tsum_congr
    intro J
    exact ((expanded_sum η ha hb hp s J.val).hasSum.tsum_fiberwise (record J.val)).tsum_eq.symm
  · simp [f,emptyWeight]

/-- The good/bad split is made on whole records. The rejected part can
be further grouped together with the empty record before applying a bound. -/
theorem partition_positive {η : ℝ} {A b p : ℤ → ℝ} (ha : Summable A) (hb : Summable b)
    (hp : Summable p) (s : Fin (n+1) → ℤ) (hn : 2 ≤ n+1)
    {W : Label n → ℝ} {Z : ℝ} (hw : HasSum W Z) (pos : ∀ i, 0 ≤ W i) (hz : 0 < Z)
    (G : Set (Label n)) (test : ∀ y : G, ∃ (m : ℕ) (f : Fin m → ℝ),
      (∑ j, |f j-1|) ≤ 1/2 ∧ actualWeight η A b p s y = W y * ∏ j, f j)
    (bad : Charged (n+1) W (fun y : ↥(Gᶜ) => W y))
    {X : Type} {loss : X → ℝ} {empty : ℝ}
    (cut : (∑' y : ↥(Gᶜ), actualWeight η A b p s y) + emptyWeight η A b p s =
      empty + ∑' x, loss x)
    (he : -(Z/4) ≤ empty) (hx : Charged (n+1) W loss) :
    0 < pathMass (mix η A b) p s := by
  refine positive_of_charges hn hw pos hz (good := fun y : G => W y)
    (g := fun y : G => actualWeight η A b p s y) ?_ ?_ (hw.summable.subtype _)
    ((actual_sum η ha hb hp s).subtype _) (fun _ => pos _) test he bad hx
  · exact hw.tsum_eq.symm.trans (hw.summable.tsum_subtype_add_tsum_subtype_compl G).symm
  · rw [path_partition η ha hb hp,← (actual_sum η ha hb hp s).tsum_subtype_add_tsum_subtype_compl G,
      add_assoc,cut,add_assoc]

#print axioms path_partition
#print axioms partition_positive
end LongRunVariance.Symbol
