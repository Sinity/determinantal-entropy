import Entropy.Contraction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Deleting off-block entries of a positive contraction changes every noisy log mass by at most
    (1-2d)²/(2d²) times the squared Hilbert-Schmidt norm of what was deleted. -/
noncomputable section
namespace Entropy
open Finset Flip
open Matrix hiding row
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Jacobi's formula on a complex line. -/
theorem jacobi (A C : Matrix ι ι ℂ) (z : ℂ) (h : (A + z • C).det ≠ 0) :
    HasDerivAt (fun s : ℂ => (A + s • C).det)
      ((A + z • C).det * ((A + z • C)⁻¹ * C).trace) z := by
  set X := A + z • C
  have hu : IsUnit X.det := isUnit_iff_ne_zero.mpr h
  let P : Polynomial ℂ := (det (1 + (Polynomial.X : Polynomial ℂ) • (X⁻¹ * C).map Polynomial.C)).divX.divX
  have e : (fun s : ℂ => (A + s • C).det) = fun s =>
      X.det * (1 + (X⁻¹ * C).trace * (s - z) + P.eval (s - z) * (s - z) ^ 2) := by
    funext s
    rw [← det_one_add_smul, ← det_mul, mul_add, mul_one, mul_smul_comm, ← mul_assoc,
      mul_nonsing_inv _ hu, one_mul]
    congr 1
    simp only [X]; module
  rw [e]
  have hs : HasDerivAt (fun s : ℂ => s - z) 1 z := (hasDerivAt_id z).sub_const z
  have hp : HasDerivAt (fun s : ℂ => P.eval (s - z)) (P.derivative.eval (z - z) * 1) z :=
    HasDerivAt.comp (h₂ := fun y => P.eval y) z (P.hasDerivAt (z - z)) hs
  have := (((hs.const_mul (X⁻¹ * C).trace).const_add 1).add (hp.mul (hs.pow 2))).const_mul X.det
  convert this using 1
  simp

section
open scoped Matrix.Norms.Operator

theorem inv_deriv (A C : Matrix ι ι ℂ) (z : ℂ) (h : (A + z • C).det ≠ 0) :
    HasDerivAt (fun s : ℂ => ((A + s • C)⁻¹ * C).trace)
      (-(((A + z • C)⁻¹ * C) * ((A + z • C)⁻¹ * C)).trace) z := by
  have hu : IsUnit (A + z • C) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  obtain ⟨u, hu⟩ := hu
  have hl : HasDerivAt (fun s : ℂ => A + s • C) C z :=
    (((hasDerivAt_id z).smul_const C).const_add A).congr_deriv (one_smul _ _)
  have hi := hasFDerivAt_ringInverse (𝕜 := ℂ) u
  rw [hu] at hi
  have hd := hi.comp_hasDerivAt z hl
  let T : Matrix ι ι ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((traceLinearMap ι ℂ ℂ).comp (LinearMap.mulRight ℂ C))
  have hT (M : Matrix ι ι ℂ) : T M = (M * C).trace := rfl
  have ht := T.hasFDerivAt.comp_hasDerivAt z hd
  have ev : (↑u⁻¹ : Matrix ι ι ℂ) = (A + z • C)⁻¹ := by
    rw [← hu, coe_units_inv]
  convert ht using 1
  · funext s
    simp [hT, nonsing_inv_eq_ringInverse]
  · refine Eq.symm ((hT _).trans ?_); simp [ev, mul_assoc]

end

/-- Delete entries between different blocks. -/
def blocked {β : Type*} [DecidableEq β] (b : ι → β) (K : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  of fun i j => if b i = b j then K i j else 0

variable {β : Type*} [DecidableEq β] (b : ι → β)

lemma blocked_sum (K : Matrix ι ι ℂ) : blocked b K = ∑ c ∈ univ.image b,
    (diagonal fun i => if b i = c then (1:ℂ) else 0)ᴴ * K *
      diagonal fun i => if b i = c then (1:ℂ) else 0 := by
  ext i j
  rw [Matrix.sum_apply, sum_eq_single_of_mem (b i) (mem_image_of_mem _ (mem_univ i))]
  · by_cases h : b i = b j
    · simp [blocked, diagonal_conjTranspose, h]
    · simp [blocked, diagonal_conjTranspose, h, Ne.symm h]
  · intro c _ hc
    simp [diagonal_conjTranspose, Ne.symm hc]

lemma blocked_pos {K : Matrix ι ι ℂ} (h : K.PosSemidef) : (blocked b K).PosSemidef := by
  rw [blocked_sum]
  exact posSemidef_sum _ fun c _ => h.conjTranspose_mul_mul_same _

theorem Contr.blocked {K : Matrix ι ι ℂ} (h : Contr K) : Contr (blocked b K) := by
  refine ⟨blocked_pos b h.pos, ?_⟩
  have e : 1 - Entropy.blocked b K = Entropy.blocked b (1 - K) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Entropy.blocked]
    · by_cases hb : b i = b j <;> simp [Entropy.blocked, hij, hb]
  rw [e]
  exact blocked_pos b h.co

lemma inv_block {A : Matrix ι ι ℂ} (hd : A.det ≠ 0) (h : ∀ i j, b i ≠ b j → A i j = 0) {i j : ι}
    (hij : b i ≠ b j) : A⁻¹ i j = 0 := by
  let E : Matrix ι ι ℂ := diagonal fun k => if b k = b j then 1 else 0
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hd
  have c : A * E = E * A := by
    ext k l
    simp only [E, mul_diagonal, diagonal_mul]
    by_cases hkl : b k = b l
    · simp [hkl, mul_comm]
    · simp [h k l hkl]
  have c' : A⁻¹ * E = E * A⁻¹ := by
    calc _ = A⁻¹ * (E * A) * A⁻¹ := by
          rw [mul_assoc, mul_assoc, mul_nonsing_inv _ hu, mul_one]
      _ = _ := by rw [← c, ← mul_assoc, nonsing_inv_mul _ hu, one_mul]
  have := congrFun (congrFun c' i) j
  simpa [E, mul_diagonal, diagonal_mul, hij] using this

/-- Row-signed difference. -/
def cutC (d : ℝ) (K L : Matrix ι ι ℂ) (x : ι → Bool) : Matrix ι ι ℂ :=
  of fun i j => sgn (x i) * ((1 - 2 * d) * (K i j - L i j))

lemma pattern_line (K L : Matrix ι ι ℂ) (d : ℝ) (x : ι → Bool) (t : ℂ) :
    pattern (noisy d ((1 - t) • L + t • K)) x = pattern (noisy d L) x + t • cutC d K L x := by
  ext i j
  change row _ i (x i) j = row _ i (x i) j + t * (sgn (x i) * _)
  cases x i <;> simp [row, noisy, sgn] <;> ring

/-- The finite cut estimate for every word. -/
theorem Contr.cut {K : Matrix ι ι ℂ} (h : Contr K) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2)
    (x : ι → Bool) :
    |Real.log (mass (noisy d K) x) - Real.log (mass (noisy d (Entropy.blocked b K)) x)| ≤
      (1-2*d)^2 / (2*d^2) * ∑ i, ∑ j, ‖K i j - Entropy.blocked b K i j‖ ^ 2 := by
  set L := Entropy.blocked b K with hLdef
  have hL : Contr L := h.blocked b
  set A := pattern (noisy d L) x
  set C := cutC d K L x
  have line (t : ℝ) : pattern (noisy d ((1 - t : ℂ) • L + (t : ℂ) • K)) x = A + (t : ℂ) • C :=
    pattern_line K L d x t
  have ct (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) := h.mix hL ht.1 ht.2
  have ne (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : (A + (t:ℂ) • C).det ≠ 0 := by
    rw [← line]; exact (ct t ht).det_ne hd hd' x
  have im (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : (A + (t:ℂ) • C).det.im = 0 := by
    rw [← line]; exact pattern_real (noisy_herm (ct t ht).pos.isHermitian d) x
  have ps (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < (A + (t:ℂ) • C).det.re := by
    rw [← line]; exact (ct t ht).mass_pos hd hd' x
  have key := Rate.jacobi_cut (f := fun t : ℝ => Real.log (A + (t:ℂ) • C).det.re)
    (g := fun t : ℝ => ((A + (t:ℂ) • C)⁻¹ * C).trace.re) (M := fun t : ℝ => (A + (t:ℂ) • C)⁻¹ * C)
    (U := (1-2*d)^2 / (2*d^2) * ∑ i, ∑ j, ‖K i j - L i j‖ ^ 2) ?_ ?_ ?_ ?_
  · simp only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero] at key
    have e : A + C = pattern (noisy d K) x := by simpa using (line 1).symm
    rw [e] at key
    exact key
  · intro t ht
    have := ((jacobi A C t (ne t ht)).real_of_complex).log (ps t ht).ne'
    convert this using 1
    rw [Complex.mul_re, im t ht, zero_mul, sub_zero, mul_div_cancel_left₀ _ (ps t ht).ne']
  · intro t ht
    have := (inv_deriv A C t (ne t ht)).real_of_complex
    simpa using this
  · have hAd : A.det ≠ 0 := hL.det_ne hd hd' x
    have z : (A⁻¹ * C).trace = 0 := by
      refine Rate.trace_start b _ _ (fun i j hij => inv_block b hAd ?_ hij) ?_
      · intro i j hij
        have hne : i ≠ j := fun e => hij (congrArg b e)
        change row _ i (x i) j = 0
        cases x i <;> simp [row, noisy, hLdef, Entropy.blocked, hij, hne]
      · intro i j hij
        simp [C, cutC, hLdef, Entropy.blocked, hij]
    simp [z]
  · intro t ht
    have ht' := Set.Ico_subset_Icc_self ht
    have hu : IsUnit (A + (t:ℂ) • C).det := isUnit_iff_ne_zero.mpr (ne t ht')
    have := Rate.energy_of_columns (A + (t:ℂ) • C)⁻¹ C (d := d) (N := 1)
      (E := ∑ i, ∑ j, ‖K i j - L i j‖ ^ 2) hd ?_ ?_
    · simpa using this
    · intro v
      have lw := (ct t ht').lower hd hd' x ((A + (t:ℂ) • C)⁻¹ *ᵥ v)
      rw [line, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec] at lw
      exact lw
    · rw [one_mul, mul_sum]
      refine le_of_eq (sum_congr rfl fun i _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hs : ‖sgn (x i)‖ = 1 := by cases x i <;> simp [sgn]
      have hc : ‖(1 - 2 * d : ℂ)‖ ^ 2 = (1 - 2 * d) ^ 2 := by
        have : (1 - 2 * d : ℂ) = ((1 - 2 * d : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [C, cutC, of_apply, norm_mul, hs, one_mul, mul_pow, hc]

end Entropy
