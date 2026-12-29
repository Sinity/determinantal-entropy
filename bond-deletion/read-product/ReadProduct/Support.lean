import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Passing association to the positive support

The finite optimizer uses positive masses and antitone tests. The input
hypothesis here uses nonnegative masses and monotone tests on the original
preorder. A finite maximum extends the negative of a support test, including
at points with no support point below them.
-/

noncomputable section
namespace ReadProduct
open Finset

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}

/-- Discard zero-mass atoms in an arbitrary weighted sum. -/
theorem sum_support (hp : ∀ t, 0 ≤ p t) (g : Ω → ℝ) :
    (∑ t : {t // 0 < p t}, p t.val * g t.val) = ∑ t, p t * g t := by
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro t ht
  have hn : ¬0 < p t := fun h => ht ⟨⟨t, h⟩, rfl⟩
  rw [le_antisymm (not_lt.mp hn) (hp t), zero_mul]

theorem support_total (hp : ∀ t, 0 ≤ p t) (hprob : ∑ t, p t = 1) :
    (∑ t : {t // 0 < p t}, p t.val) = 1 := by
  simpa only [mul_one, hprob] using sum_support hp (fun _ => 1)

variable [Preorder Ω]

omit [Fintype Ω] in
private theorem extend_negative {P : Ω → Prop} [Fintype (Subtype P)]
    (hne : (univ : Finset (Subtype P)).Nonempty)
    {u : Subtype P → ℝ} (hu : Antitone u) :
    ∃ U : Ω → ℝ, Monotone U ∧ ∀ t : Subtype P, U t.val = -u t := by
  classical
  obtain ⟨a, _, ha⟩ := univ.exists_max_image u hne
  let F (x : Ω) (t : Subtype P) := if t.val ≤ x then -u t else -u a
  refine ⟨fun x => univ.sup' hne (F x), ?_, ?_⟩
  · intro x y hxy
    refine sup'_mono_fun fun t ht => ?_
    by_cases h : t.val ≤ x
    · simp [F, h, h.trans hxy]
    · simp only [F, ite_eq_right h]
      split
      · exact neg_le_neg (ha t ht)
      · exact le_rfl
  · intro t
    apply le_antisymm
    · refine sup'_le _ _ fun s hs => ?_
      dsimp [F]
      split
      · next h => exact neg_le_neg (hu (show s ≤ t from h))
      · exact neg_le_neg (ha t (mem_univ t))
    · exact le_sup'_of_le _ (mem_univ t) (by simp [F])

/-- Positive association of all increasing tests implies the decreasing-test
inequality on the induced preorder of positive-mass states. -/
theorem support_association (hp : ∀ t, 0 ≤ p t) (hprob : ∑ t, p t = 1)
    (hassoc : ∀ u v : Ω → ℝ, Monotone u → Monotone v →
      (∑ t, p t * u t) * (∑ t, p t * v t) ≤ ∑ t, p t * (u t * v t))
    (u v : {t // 0 < p t} → ℝ) (hu : Antitone u) (hv : Antitone v) :
    (∑ t : {t // 0 < p t}, p t.val * u t) * (∑ t : {t // 0 < p t}, p t.val * v t) ≤
      ∑ t : {t // 0 < p t}, p t.val * (u t * v t) := by
  have hne : (univ : Finset {t // 0 < p t}).Nonempty := by
    by_contra h
    have hh := support_total hp hprob
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hh
    exact zero_ne_one hh
  obtain ⟨U, hU, hUeq⟩ := extend_negative hne hu
  obtain ⟨V, hV, hVeq⟩ := extend_negative hne hv
  have h := hassoc U V hU hV
  rw [← sum_support hp U, ← sum_support hp V, ← sum_support hp (fun t => U t * V t)] at h
  simpa only [hUeq, hVeq, mul_neg, neg_mul, neg_neg, sum_neg_distrib] using h

end ReadProduct
