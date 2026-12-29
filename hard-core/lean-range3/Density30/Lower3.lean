import Density30.Attained
import Density30.Window
import Density30.Integer3
import GapRealization
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # The lower bound at range three

A free site acts on the state by `T`, a mark by `H`, and an empty site by `T - H`. The states
whose readings after any number of empty sites are nonnegative form a cone. It is preserved by all
three maps because the return maps `R * X ^ n * U` are nonnegative. -/

open MeasureTheory Matrix
open HardCoreTransfer.Gap (act act_append)

/-- The weight of a mask in a linear model, from `GapRealization`. -/
local notation "gapWeight" => HardCoreTransfer.Gap.weight

namespace Density30

/-- Window weights from a linear model with an invariant cone, for every range. -/
theorem WindowLaw.of_cone {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (r : E) (L : E →ₗ[ℝ] ℝ) (T H : E →ₗ[ℝ] E)
    (hLr : L r = 1) (hTr : T r = r) (hLT : ∀ x, L (T x) = L x)
    (hTk : ∀ x, T^[k] x = L x • r) (hHH : ∀ x, H (H x) = 0)
    (G : Set E) (hr : r ∈ G) (ha : ∀ {x y}, x ∈ G → y ∈ G → x + y ∈ G)
    (hB : ∀ x ∈ G, (T - H) x ∈ G) (hH : ∀ x ∈ G, H x ∈ G)
    (hL : ∀ x ∈ G, 0 ≤ L x) : WindowLaw k (gapWeight r L T H) := by
  have hT (x) (hx : x ∈ G) : T x ∈ G := by
    simpa only [LinearMap.sub_apply, sub_add_cancel] using ha (hB x hx) (hH x hx)
  have free (n : ℕ) (x : E) : act T H (List.replicate n none) x = T^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, Function.iterate_succ_apply', ← ih]
      rfl
  constructor
  · intro a
    apply hL
    induction a with
    | nil => exact hr
    | cons c a ih =>
      match c with
      | none => exact hT _ ih
      | some true => exact hH _ ih
      | some false => exact hB _ ih
  · exact hLr
  · intro a
    exact hLT _
  · intro a
    simp only [HardCoreTransfer.Gap.weight, act_append, act, LinearMap.comp_apply, LinearMap.id_apply, hTr]
  · intro a b
    simp only [HardCoreTransfer.Gap.weight, act_append, act, LinearMap.comp_apply, LinearMap.sub_apply,
      map_sub, sub_add_cancel]
  · change L (H (H r)) = 0
    rw [hHH, map_zero]
  · intro a b
    simp only [HardCoreTransfer.Gap.weight, act_append, free, hTk, map_smul, smul_eq_mul]
    exact mul_comm _ _

namespace Lower3

/-- An integer matrix as a real linear map. -/
noncomputable def lin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  Matrix.mulVecLin (A.map (Int.cast : ℤ → ℝ))

theorem lin_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℤ) (B : Matrix (Fin m) (Fin n) ℤ)
    (x : Fin n → ℝ) : lin (A * B) x = lin A (lin B x) := by
  have : (A * B).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  simp only [lin, Matrix.mulVecLin_apply, this, Matrix.mulVec_mulVec]

theorem lin_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} (h : ∀ i j, 0 ≤ A i j)
    {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin m) : 0 ≤ lin A x i := by
  simp only [lin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (Int.cast_nonneg (h i j)) (hx j)

theorem S_pos : (0 : ℝ) < S := by norm_num [S]

/-- Writing a mark after reading it, with the correct scale. -/
noncomputable def H : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) := (S : ℝ)⁻¹ • (lin U).comp (lin R)

/-- The total weight of a state. -/
noncomputable def L : (Fin 7 → ℝ) →ₗ[ℝ] ℝ := ((3817 : ℝ) / 10 ^ 11) • LinearMap.proj 0

/-- The state with no information about the sites to the right. -/
noncomputable def r : Fin 7 → ℝ := ![10 ^ 11 / 3817, 0, 0, 0, 0, 0, 0]

theorem T_apply (x : Fin 7 → ℝ) : lin T x = ![x 0, 0, 0, x 1, x 2, x 3, x 4] := by
  funext i
  fin_cases i <;> simp [lin, T, Matrix.mulVec, dotProduct, Fin.sum_univ_seven]

theorem T_three (x : Fin 7 → ℝ) : (lin T)^[3] x = L x • r := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, T_apply]
  funext i
  fin_cases i <;> simp [L, r]
  field_simp

theorem RU (v : Fin 2 → ℝ) : lin R (lin U v) = 0 := by
  rw [← lin_mul, show R * U = 0 by decide +kernel]
  simp [lin]

theorem R_r : lin R r = ![(S : ℝ), S] := by
  funext i
  fin_cases i <;> simp [lin, R, r, S, Matrix.mulVec, dotProduct, Fin.sum_univ_seven] <;> norm_num

theorem L_U (v : Fin 2 → ℝ) : L (lin U v) = 3817 / 10 ^ 11 * (8266906 * v 0 + 1733094 * v 1) := by
  simp [L, lin, U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The empty site, up to the scale. -/
theorem X_apply (x : Fin 7 → ℝ) : lin X x = (S : ℝ) • (lin T - H) x := by
  have e : X = S • T - U * R := by decide +kernel
  have : lin X x = (S : ℝ) • lin T x - lin (U * R) x := by
    rw [e]
    funext i
    simp only [lin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
      Int.cast_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [this, LinearMap.sub_apply, smul_sub, H, LinearMap.smul_apply, LinearMap.comp_apply,
    smul_inv_smul₀ S_pos.ne', lin_mul]

theorem X_pow (n : ℕ) (x : Fin 7 → ℝ) : lin (X ^ n) x = (S : ℝ) ^ n • (lin T - H)^[n] x := by
  induction n with
  | zero => simp [lin]
  | succ n ih =>
    rw [pow_succ', lin_mul, ih, map_smul, X_apply, Function.iterate_succ_apply', smul_smul,
      ← pow_succ]

/-- Nonnegative readings after any number of empty sites. -/
def G : Set (Fin 7 → ℝ) := {x | ∀ n i, 0 ≤ lin R ((lin T - H)^[n] x) i}

theorem iterate_add (n : ℕ) (x y : Fin 7 → ℝ) :
    (lin T - H)^[n] (x + y) = (lin T - H)^[n] x + (lin T - H)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

theorem iterate_smul (n : ℕ) (a : ℝ) (x : Fin 7 → ℝ) :
    (lin T - H)^[n] (a • x) = a • (lin T - H)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_smul]

theorem G_add {x y : Fin 7 → ℝ} (hx : x ∈ G) (hy : y ∈ G) : x + y ∈ G := by
  intro n i
  rw [iterate_add, map_add]
  exact add_nonneg (hx n i) (hy n i)

theorem G_smul {a : ℝ} (ha : 0 ≤ a) {x : Fin 7 → ℝ} (hx : x ∈ G) : a • x ∈ G := by
  intro n i
  rw [iterate_smul, map_smul]
  exact mul_nonneg ha (hx n i)

theorem G_empty {x : Fin 7 → ℝ} (hx : x ∈ G) : (lin T - H) x ∈ G := fun n i => hx (n + 1) i

/-- The certificate: a mark leaves a state in the cone. -/
theorem U_mem {v : Fin 2 → ℝ} (hv : ∀ j, 0 ≤ v j) : lin U v ∈ G := by
  intro n i
  have p : 0 < (S : ℝ) ^ n := pow_pos S_pos n
  have e : lin (R * X ^ n * U) v = (S : ℝ) ^ n • lin R ((lin T - H)^[n] (lin U v)) := by
    rw [lin_mul, lin_mul, X_pow, map_smul]
  have := lin_nonneg (fun i j => entry_nonneg i j n) hv i
  rw [e, Pi.smul_apply, smul_eq_mul] at this
  exact nonneg_of_mul_nonneg_right this p

theorem H_mem {x : Fin 7 → ℝ} (hx : x ∈ G) : H x ∈ G :=
  G_smul (inv_nonneg.mpr S_pos.le) (U_mem fun j => hx 0 j)

theorem T_mem {x : Fin 7 → ℝ} (hx : x ∈ G) : lin T x ∈ G := by
  simpa only [LinearMap.sub_apply, sub_add_cancel] using G_add (G_empty hx) (H_mem hx)

theorem r_mem : r ∈ G := by
  have h := T_mem (T_mem (T_mem (U_mem (v := ![1, 1]) (by intro j; fin_cases j <;> simp))))
  have e : (lin T)^[3] (lin U ![1, 1]) ∈ G := h
  rw [T_three, L_U] at e
  have := G_smul (a := (3817 / 10 ^ 4)⁻¹) (by norm_num) e
  rw [smul_smul] at this
  convert this using 1
  norm_num

theorem L_nonneg {x : Fin 7 → ℝ} (hx : x ∈ G) : 0 ≤ L x := by
  have h : (lin T)^[3] x ∈ G := T_mem (T_mem (T_mem hx))
  rw [T_three] at h
  have := h 0 0
  rw [Function.iterate_zero, id_eq, map_smul, R_r] at this
  exact nonneg_of_mul_nonneg_left this S_pos

theorem windowLaw : WindowLaw 3 (gapWeight r L (lin T) H) := by
  refine .of_cone r L (lin T) H ?_ ?_ ?_ T_three ?_ G r_mem G_add (fun _ => G_empty)
    (fun _ => H_mem) (fun _ => L_nonneg)
  · simp [L, r]
  · rw [T_apply]; simp [r]
  · intro x; rw [T_apply]; simp [L]
  · intro x
    simp only [H, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, RU, map_zero, smul_zero]

theorem density : gapWeight r L (lin T) H [some true] = 3817 / 10 ^ 4 := by
  change L (H r) = _
  rw [H, LinearMap.smul_apply, LinearMap.comp_apply, R_r, map_smul, L_U]
  simp [S]
  norm_num

end Lower3

/-- A stationary three-dependent hard-core process of density `0.3817`. -/
theorem mem_densities_three : 3817 / 10 ^ 4 ∈ densities.{0} 3 := by
  obtain ⟨μ, h, d⟩ := Lower3.windowLaw.exists_hardCore
  exact ⟨_, _, _, μ, h, d.trans Lower3.density⟩

theorem le_M_three : 3817 / 10 ^ 4 ≤ M 3 := (isGreatest_M 3).2 mem_densities_three

end Density30
