import Extraction.Palm
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace Extraction
open MeasureTheory Matrix Finset Filter Topology

theorem affine_vandermonde {n : ℕ} (a b : ℝ) (v : Fin n → ℝ) :
    (vandermonde fun i => b*v i + a).det^2 =
      b^(n*(n-1)) * (vandermonde v).det^2 := by
  rw [det_vandermonde_add (fun i => b*v i) a]
  have e : (vandermonde fun i => b*v i) =
      Matrix.of (fun i (j : Fin n) => b^j.val * (vandermonde v) i j) := by
    ext i j
    simp [vandermonde_apply,mul_pow]
  rw [e,det_mul_row,mul_pow,prod_pow_eq_pow_sum,← pow_mul,
    Fin.sum_univ_eq_sum_range (fun j => j),sum_range_id_mul_two]

variable {Z α : Type} [MeasurableSpace Z] {ν : Measure Z}
    {l : Filter α} [l.IsCountablyGenerated]

/-- After rescaling the r internal coordinates, the width contributes r
powers in the Jacobian and (r+2)(r+1) in the squared determinant. -/
theorem local_limit (r : ℕ) (d : ℝ) (ε a : α → ℝ) (he : ∀ᶠ u in l, ε u ≠ 0)
    (v : Z → Fin (r+2) → ℝ) (B : α → Z → ℝ) (F bound : Z → ℝ)
    (meas : ∀ᶠ u in l, AEStronglyMeasurable
      (fun z => (vandermonde (v z)).det^2 * B u z) ν)
    (dom : ∀ᶠ u in l, ∀ᵐ z ∂ν, ‖(vandermonde (v z)).det^2 * B u z‖ ≤ bound z)
    (int : Integrable bound ν)
    (lim : ∀ᵐ z ∂ν, Tendsto (fun u => B u z) l (𝓝 (F z))) :
    Tendsto (fun u => (ε u ^ ((r+2)*(r+1)+r))⁻¹ *
      (∫ z, (ε u*d)^r * (vandermonde fun i => ε u*d*v z i + a u).det^2 * B u z ∂ν)) l
      (𝓝 ((∫ z, (vandermonde (v z)).det^2 * F z ∂ν) * d^((r+2)*(r+1)+r))) := by
  have g := tendsto_integral_filter_of_dominated_convergence bound meas dom int
    (f := fun z => (vandermonde (v z)).det^2 * F z)
    (lim.mono fun z hz => hz.const_mul _)
  apply (g.mul_const (d^((r+2)*(r+1)+r))).congr'
  filter_upwards [he] with u hu
  rw [← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [affine_vandermonde,show r+2-1 = r+1 by omega,pow_add,pow_add,
    mul_pow,mul_pow]
  field_simp
  <;> ring

#print axioms affine_vandermonde
#print axioms local_limit

variable {X K J : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] [NeZero μ]
    [Field K] [Fintype J] [DecidableEq J] [TopologicalSpace X] [OpensMeasurableSpace X]
    [Measure.IsOpenPosMeasure μ] {ι : ℝ →+* K} {P : X → X → ℝ}
    {A : Matrix J J K} {R : J → X → K} {C : X → J → K} {D : X → X → K}

theorem Pinned.no_local_integral [l.NeBot] (h : Pinned ι μ P A R C D)
    {U : Set (Fin 5 ⊕ Fin 5 → X)} (hu : IsOpen U) (hc : ContinuousOn (cross P 5) U)
    (y : α → Fin 5 ⊕ Fin 5 → X) (hy : ∀ᶠ u in l, y u ∈ U)
    {t : Fin 5 → ℝ} (ht : Function.Injective t) (hp : ∀ i, 0 < t i)
    {r : ℕ} (hr : 1 ≤ r) (ε : α → ℝ) (he : ∀ᶠ u in l, ε u ≠ 0)
    (a : Fin 5 → α → ℝ) (v : Z → Fin (r+2) → ℝ)
    (B : Fin 5 → Fin 5 → α → Z → ℝ) (F bound : Z → ℝ)
    (density : ∀ i j, ∀ᶠ u in l, P (y u (.inl i)) (y u (.inr j)) =
      ∫ z, (ε u*(t i + (t j)⁻¹))^r *
        (vandermonde fun k => ε u*(t i + (t j)⁻¹)*v z k + a i u).det^2 * B i j u z ∂ν)
    (meas : ∀ i j, ∀ᶠ u in l, AEStronglyMeasurable
      (fun z => (vandermonde (v z)).det^2 * B i j u z) ν)
    (dom : ∀ i j, ∀ᶠ u in l, ∀ᵐ z ∂ν, ‖(vandermonde (v z)).det^2 * B i j u z‖ ≤ bound z)
    (int : Integrable bound ν)
    (lim : ∀ i j, ∀ᵐ z ∂ν, Tendsto (fun u => B i j u z) l (𝓝 (F z)))
    (nz : (∫ z, (vandermonde (v z)).det^2 * F z ∂ν) ≠ 0) : False := by
  apply h.no_gap hu hc y hy (fun u => (ε u ^ ((r+2)*(r+1)+r))⁻¹) ht hp hr nz
  intro i j
  apply (local_limit r (t i + (t j)⁻¹) ε (a i) he v (B i j) F bound
    (meas i j) (dom i j) int (lim i j)).congr'
  filter_upwards [density i j] with u hu'
  rw [hu']

#print axioms Pinned.no_local_integral
end Extraction
