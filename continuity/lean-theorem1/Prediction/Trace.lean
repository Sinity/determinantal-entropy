-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction.Weighted
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! A finite box in Hilbert space. Let W be the subspace of a finite-dimensional space L that is cut
    out by m linear conditions. For every finite part of an orthonormal system the sum of the squared
    projections onto L exceeds the sum for W by at most m. This is Bessel's inequality for the
    orthogonal complement of W in L. The lemma `rank_bound` is from `AlmostEndpoints.lean` in
    `continuity/lean` at commit 4694fc02. -/
noncomputable section
namespace Prediction
open Finset Module
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem rank_bound {I A : Type*} [Fintype I] [Fintype A] (C : (I → ℂ) →ₗ[ℂ] (A → ℂ)) :
    Fintype.card I ≤ Fintype.card A + finrank ℂ (LinearMap.ker C) := by
  have h := C.finrank_range_add_finrank_ker
  have h' := (LinearMap.range C).finrank_le
  rw [finrank_pi] at h h'
  omega

/-- The squared projections of an orthonormal system onto a space of dimension n add up to at most n. -/
lemma sum_proj_le {J : Type*} {e : J → H} (he : Orthonormal ℂ e) (Q : Finset J) (S : Submodule ℂ H)
    [FiniteDimensional ℂ S] : ∑ j ∈ Q, ‖S.starProjection (e j)‖ ^ 2 ≤ finrank ℂ S := by
  let b := stdOrthonormalBasis ℂ S
  have a (x : H) : ‖S.starProjection x‖ ^ 2 = ∑ i, ‖⟪(b i : H), x⟫_ℂ‖ ^ 2 := by
    have := b.sum_sq_norm_inner_right (S.orthogonalProjectionOnto x)
    rw [← S.coe_orthogonalProjectionOnto_apply, Submodule.norm_coe, ← this]
    refine sum_congr rfl fun i _ => ?_
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  simp only [a]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_).trans (by simp)
  have := he.sum_inner_products_le (b i : H) (s := Q)
  rw [show ‖(b i : H)‖ = 1 from b.orthonormal.1 i, one_pow] at this
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) this
  rw [← inner_conj_symm, RCLike.norm_conj]

lemma proj_infDist (S : Submodule ℂ H) [S.HasOrthogonalProjection] (x : H) :
    ‖S.starProjection x‖ ^ 2 = ‖x‖ ^ 2 - Metric.infDist x S ^ 2 := by
  rw [← S.dist_starProjection_eq_infDist, dist_eq_norm, Submodule.norm_sq_eq_add_norm_sq_starProjection x S,
    S.starProjection_orthogonal_val]
  ring

/-- Projections onto nested spaces. -/
lemma proj_split {W L : Submodule ℂ H} [FiniteDimensional ℂ L] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ (Wᗮ ⊓ L : Submodule ℂ H)] (h : W ≤ L) (x : H) :
    ‖L.starProjection x‖ ^ 2 = ‖W.starProjection x‖ ^ 2 + ‖(Wᗮ ⊓ L).starProjection x‖ ^ 2 := by
  have m := W.starProjection_apply_mem x
  have e : (Wᗮ ⊓ L).starProjection x = L.starProjection x - W.starProjection x := by
    refine Submodule.eq_starProjection_of_mem_orthogonal ⟨?_, L.sub_mem (L.starProjection_apply_mem x) (h m)⟩ ?_
    · have a := Submodule.orthogonal_le h (L.sub_starProjection_mem_orthogonal x)
      have b := W.sub_starProjection_mem_orthogonal x
      have := Wᗮ.sub_mem b a
      rwa [sub_sub_sub_cancel_left] at this
    · have a := Submodule.orthogonal_le (inf_le_right : Wᗮ ⊓ L ≤ L) (L.sub_starProjection_mem_orthogonal x)
      have b := Submodule.orthogonal_le (inf_le_left : Wᗮ ⊓ L ≤ Wᗮ) (W.le_orthogonal_orthogonal m)
      have := (Wᗮ ⊓ L)ᗮ.add_mem a b
      rwa [sub_add, sub_sub_eq_add_sub, ← sub_sub_eq_add_sub] at this
  have o : ⟪W.starProjection x, (Wᗮ ⊓ L).starProjection x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp ((Wᗮ ⊓ L).starProjection_apply_mem x).1 _ m
  have s : L.starProjection x = W.starProjection x + (Wᗮ ⊓ L).starProjection x := by rw [e]; abel
  rw [s, sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ o

/-- **Count on a box.** Q' ⊆ Q are finite sets of an orthonormal system e. Every e j, j ∈ Q', is
    ε-close to the image of an injective map Φ on ℂ^I. If Φ maps the solutions of card A linear
    equations into K, then the squared projections of the e j, j ∈ Q, onto K add up to at least
    (1 - ε) #Q' - card A. -/
theorem count [CompleteSpace H] {J I A : Type*} [Fintype I] [Fintype A] {e : J → H}
    (he : Orthonormal ℂ e) {Q Q' : Finset J} (hQ : Q' ⊆ Q) (Φ : (I → ℂ) →ₗ[ℂ] H)
    (inj : Function.Injective Φ) (C : (I → ℂ) →ₗ[ℂ] (A → ℂ)) (K : Submodule ℂ H)
    (sub : ∀ a, C a = 0 → Φ a ∈ K) {ε : ℝ} (near : ∀ j ∈ Q', ∃ a, ‖e j - Φ a‖ ^ 2 ≤ ε) :
    (1 - ε) * #Q' - Fintype.card A ≤ ∑ j ∈ Q, (1 - Metric.infDist (e j) K ^ 2) := by
  let L := LinearMap.range Φ
  let W := (LinearMap.ker C).map Φ
  have WL : W ≤ L := LinearMap.map_le_range
  have fS : FiniteDimensional ℂ (Wᗮ ⊓ L : Submodule ℂ H) := Submodule.finiteDimensional_of_le inf_le_right
  have dL : finrank ℂ L = Fintype.card I := by
    rw [LinearMap.finrank_range_of_inj inj, finrank_pi]
  have dW : finrank ℂ W = finrank ℂ (LinearMap.ker C) := (Submodule.equivMapOfInjective Φ inj _).finrank_eq.symm
  have dS : (finrank ℂ (Wᗮ ⊓ L : Submodule ℂ H) : ℝ) ≤ Fintype.card A := by
    have a := Submodule.finrank_add_inf_finrank_orthogonal WL
    have b := rank_bound C
    exact_mod_cast (by omega : finrank ℂ (Wᗮ ⊓ L : Submodule ℂ H) ≤ Fintype.card A)
  have low : (1 - ε) * #Q' ≤ ∑ j ∈ Q, ‖L.starProjection (e j)‖ ^ 2 := by
    calc
      _ = ∑ j ∈ Q', (1 - ε) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Q', ‖L.starProjection (e j)‖ ^ 2 := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨a, ha⟩ := near j hj
        rw [proj_infDist, he.1 j, one_pow]
        have : Metric.infDist (e j) L ≤ ‖e j - Φ a‖ := by
          rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem ⟨a, rfl⟩
        have := pow_le_pow_left₀ Metric.infDist_nonneg this 2
        linarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hQ fun _ _ _ => sq_nonneg _
  have mid : ∑ j ∈ Q, ‖W.starProjection (e j)‖ ^ 2 ≤ ∑ j ∈ Q, (1 - Metric.infDist (e j) K ^ 2) := by
    refine sum_le_sum fun j _ => ?_
    rw [proj_infDist, he.1 j, one_pow]
    have sW : (W : Set H) ⊆ K := by
      rintro _ ⟨a, ha, rfl⟩
      exact sub a ha
    have := pow_le_pow_left₀ Metric.infDist_nonneg
      (Metric.infDist_le_infDist_of_subset (x := e j) sW W.nonempty) 2
    linarith
  have spl : ∑ j ∈ Q, ‖L.starProjection (e j)‖ ^ 2 =
      ∑ j ∈ Q, ‖W.starProjection (e j)‖ ^ 2 + ∑ j ∈ Q, ‖(Wᗮ ⊓ L).starProjection (e j)‖ ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => proj_split WL _
  have := sum_proj_le he Q (Wᗮ ⊓ L)
  linarith

end Prediction
