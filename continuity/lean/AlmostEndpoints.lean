-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Stationary defects and the punctured exterior

The inputs are scalar diagonal estimates, calibration on two exterior events,
and residual vector data. No Fourier or determinantal assumptions are implicit.
-/
namespace AlmostEndpoints
open MeasureTheory Filter
open scoped ComplexInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A stationary nonnegative diagonal with arbitrarily small average upper
bounds on nonempty boxes vanishes simultaneously at every site. -/
theorem vanishing {ι : Type*} [Countable ι] [IsProbabilityMeasure μ]
    (d : ι → Ω → ℝ) (o : ι) (hi : ∀ j, Integrable (d j) μ)
    (hn : ∀ j, 0 ≤ᵐ[μ] d j)
    (hs : ∀ j, ∫ x, d j x ∂μ = ∫ x, d o x ∂μ)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ Q : Finset ι, Q.Nonempty ∧
      ∀ᵐ x ∂μ, ∑ j ∈ Q, d j x ≤ Q.card * ε) :
    ∀ᵐ x ∂μ, ∀ j, d j x = 0 := by
  have hz : (∫ x, d o x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae (hn o))
    by_contra! h
    obtain ⟨Q, hQ, hbound⟩ := hb _ (half_pos h)
    have hsum := integral_mono_ae (integrable_finsetSum Q (fun j _ => hi j))
      (integrable_const _) hbound
    rw [integral_finsetSum _ (fun j _ => hi j), integral_const] at hsum
    simp only [hs, Finset.sum_const, nsmul_eq_mul, probReal_univ, one_smul] at hsum
    have hc : (0 : ℝ) < Q.card := by exact_mod_cast Finset.card_pos.mpr hQ
    exact (not_lt_of_ge hsum) (mul_lt_mul_of_pos_left (half_lt_self h) hc)
  apply ae_all_iff.mpr
  intro j
  exact (integral_eq_zero_iff_of_nonneg_ae (hn j) (hi j)).mp ((hs j).trans hz)

/-- Calibration on the failure event alone suffices. Here c is the site
colour indicator and p its exterior conditional probability. -/
theorem support_transfer {F : Set Ω} (hF : MeasurableSet F) {p c : Ω → ℝ}
    (hi : Integrable p μ) (hn : 0 ≤ᵐ[μ] p)
    (cal : ∫ x in Fᶜ, p x ∂μ = ∫ x in Fᶜ, c x ∂μ)
    (pivot : ∀ᵐ x ∂μ, x ∉ F → c x = 0) :
    ∀ᵐ x ∂μ, 0 < p x → x ∈ F := by
  have hc : c =ᵐ[μ.restrict Fᶜ] 0 := (ae_restrict_iff' hF.compl).mpr pivot
  have hp : p =ᵐ[μ.restrict Fᶜ] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hn) hi.integrableOn).mp
      (cal.trans ((integral_congr_ae hc).trans (integral_zero _ _)))
  filter_upwards [(ae_restrict_iff' hF.compl).mp hp] with x hx hpos
  exact Classical.byContradiction fun h => (ne_of_gt hpos) (hx h)

/- Totality after adjoining just u forces reciprocal residual energies.
M is the common orthogonal complement before the site was restored. -/
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def Fills (M : Submodule ℂ E) (u : E) : Prop :=
  ∀ z ∈ M, ⟪u, z⟫ = 0 → z = 0

theorem reciprocal {M : Submodule ℂ E} {u v : E} (hu : u ∈ M) (hv : v ∈ M)
    (pair : ⟪u, v⟫ = 1) (full : Fills M u) :
    ‖u‖ ^ 2 * ‖v‖ ^ 2 = 1 := by
  have he : ⟪u, u⟫ • v - u = 0 := by
    apply full _ (M.sub_mem (M.smul_mem _ hv) hu)
    rw [inner_sub_right, inner_smul_right, pair, mul_one, sub_self]
  have rev : ⟪v, u⟫ = 1 := by rw [← inner_conj_symm, pair, map_one]
  have h := congrArg (fun z => ⟪v, z⟫) he
  rw [inner_sub_right, inner_smul_right, rev, inner_zero_right, sub_eq_zero,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_one]
  exact h

theorem collapse {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b = 1) :
    1 / (1 + a) = 1 - 1 / (1 + b) := by
  have h₁ : 1 + a ≠ 0 := by linarith
  have h₂ : 1 + b ≠ 0 := by linarith
  field_simp
  linarith

/-- p is the conditional probability of a one, c its indicator. P and N
are the plus and minus feasibility events. Only the actual completion
must be total. The inequalities are the two exterior bounds. -/
theorem endpoints [IsProbabilityMeasure μ] {P N : Set Ω}
    (hP : MeasurableSet P) (hN : MeasurableSet N) (p c : Ω → ℝ)
    (hi : Integrable p μ) (range : ∀ᵐ x ∂μ, 0 ≤ p x ∧ p x ≤ 1)
    (calP : ∫ x in Pᶜ, 1 - p x ∂μ = ∫ x in Pᶜ, 1 - c x ∂μ)
    (calN : ∫ x in Nᶜ, p x ∂μ = ∫ x in Nᶜ, c x ∂μ)
    (piv : ∀ᵐ x ∂μ, (x ∉ P → 1 - c x = 0) ∧ (x ∉ N → c x = 0))
    (u v : Ω → E) (M : Ω → Submodule ℂ E)
    (bounds : ∀ᵐ x ∂μ, (x ∈ P → 1 / (1 + ‖u x‖ ^ 2) ≤ p x) ∧
      (x ∈ N → p x ≤ 1 - 1 / (1 + ‖v x‖ ^ 2)))
    (geom : ∀ᵐ x ∂μ, x ∈ P → x ∈ N → u x ∈ M x ∧ v x ∈ M x ∧
      ⟪u x, v x⟫ = 1 ∧ (Fills (M x) (u x) ∨ Fills (M x) (v x))) :
    ∀ᵐ x ∂μ, x ∈ P ∧ x ∈ N ∧ 0 < p x ∧ p x < 1 ∧
      ‖u x‖ ^ 2 * ‖v x‖ ^ 2 = 1 ∧
      1 / (1 + ‖u x‖ ^ 2) = p x ∧ p x = 1 - 1 / (1 + ‖v x‖ ^ 2) := by
  have hp := support_transfer hP ((integrable_const (1 : ℝ)).sub hi)
    (range.mono fun _ h => sub_nonneg.mpr h.2) calP (piv.mono fun _ h => h.1)
  have hn := support_transfer hN hi (range.mono fun _ h => h.1) calN (piv.mono fun _ h => h.2)
  filter_upwards [hp, hn, bounds, geom] with x h₁ h₂ hb hg
  have pos : x ∈ P → 0 < p x := fun h =>
    lt_of_lt_of_le (one_div_pos.mpr (by linarith [sq_nonneg ‖u x‖])) (hb.1 h)
  have small : x ∈ N → p x < 1 := fun h =>
    lt_of_le_of_lt (hb.2 h) (sub_lt_self _ (one_div_pos.mpr (by linarith [sq_nonneg ‖v x‖])))
  change 0 < 1 - p x → x ∈ P at h₁
  have a : x ∈ P := h₁ (by
    rcases lt_or_ge (p x) 1 with h | h
    · exact sub_pos.mpr h
    · exact sub_pos.mpr (small (h₂ (by linarith))))
  have b := h₂ (pos a)
  obtain ⟨hu, hv, pair, full⟩ := hg a b
  have r : ‖u x‖ ^ 2 * ‖v x‖ ^ 2 = 1 := by
    rcases full with f | f
    · exact reciprocal hu hv pair f
    · rw [mul_comm]
      exact reciprocal hv hu (by rw [← inner_conj_symm, pair, map_one]) f
  have eq := collapse (sq_nonneg _) (sq_nonneg _) r
  exact ⟨a, b, pos a, small b, r, le_antisymm (hb.1 a) ((hb.2 b).trans eq.ge),
    le_antisymm (hb.2 b) (eq.ge.trans (hb.1 a))⟩

#print axioms vanishing
#print axioms endpoints
/-! ## A finite box

I indexes inner translates, A the forbidden sites, J the usable sites.
C records the forbidden coefficients. R reads the remaining coordinates
on the kernel. In the application injectivity uses the nonzero multiplier.
-/
variable {I A J : Type*} [Fintype I] [Fintype A] [Fintype J]

theorem rank_bound (C : (I → ℂ) →ₗ[ℂ] (A → ℂ)) :
    Fintype.card I ≤ Fintype.card A + Module.finrank ℂ (LinearMap.ker C) := by
  have h := C.finrank_range_add_finrank_ker
  have h' := (LinearMap.range C).finrank_le
  rw [Module.finrank_pi] at h h'
  omega

theorem usable (C : (I → ℂ) →ₗ[ℂ] (A → ℂ))
    (R : LinearMap.ker C →ₗ[ℂ] (J → ℂ)) (hr : Function.Injective R) :
    Fintype.card I ≤ Fintype.card A + Fintype.card J := by
  have h := LinearMap.finrank_le_finrank_of_injective hr
  rw [Module.finrank_pi] at h
  exact (rank_bound C).trans (Nat.add_le_add_left h _)

/-- The trace inside the box is bounded below by the deterministic
interior mass minus the number of forbidden sites. The trace identities
and monotonicity under subspace inclusion are supplied as inequalities. -/
theorem inside (C : (I → ℂ) →ₗ[ℂ] (A → ℂ))
    {mass leak tr : ℝ} (det : mass + leak ≤ Fintype.card I)
    (sub : (Module.finrank ℂ (LinearMap.ker C) : ℝ) ≤ tr + leak) :
    mass - Fintype.card A ≤ tr := by
  have h : (Fintype.card I : ℝ) ≤ (Fintype.card A : ℝ) +
      (Module.finrank ℂ (LinearMap.ker C) : ℝ) := by exact_mod_cast rank_bound C
  linarith

#print axioms usable
#print axioms inside

/-- Combine both colours on one box. The two deterministic deficits
include boundary and leakage losses. -/
theorem box {ι : Type*} (Q : Finset ι) (u v : ι → ℝ)
    {a b e f : ℝ} (partition : a + b = Q.card)
    (plus : Q.card - e - a ≤ ∑ j ∈ Q, u j)
    (minus : Q.card - f - b ≤ ∑ j ∈ Q, v j) :
    ∑ j ∈ Q, (1 - u j - v j) ≤ e + f := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  linarith

#print axioms box

end AlmostEndpoints
