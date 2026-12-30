import Extraction
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Positivity

noncomputable section
namespace Extraction
open Matrix Filter Topology
variable {m : ℕ}

def gramPower (t : Fin m → ℝ) (s : ℕ) :=
  Matrix.of fun i j => (t i * t j + 1)^s

lemma gram_identity (t v : Fin m → ℝ) (s : ℕ) :
    ∑ i, v i * (gramPower t s *ᵥ v) i =
      ∑ k ∈ Finset.range (s+1), (s.choose k : ℝ) * (∑ i, v i * t i ^ k)^2 := by
  simp only [gramPower,Matrix.mulVec,dotProduct,Matrix.of_apply,add_pow,one_pow,mul_one,
    Finset.sum_mul,Finset.mul_sum]
  -- Expand by coordinates before interchanging the degree and sample sums.
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

/-- Reciprocal sample locations give an explicit witness for every s ≥ m−1. -/
theorem gram_det {t : Fin m → ℝ} (ht : Function.Injective t) {s : ℕ} (hs : m ≤ s+1) :
    (gramPower t s).det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have H := gram_identity t v s
  rw [hz] at H
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero] at H
  apply hv
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ht
  intro k
  have hk : k.val ≤ s := by omega
  have hp : (s.choose k.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  have e := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp H.symm
    k.val (Finset.mem_range.mpr (by omega))
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left hp)

#print axioms gram_det

theorem missed_rank {α : Type} {l : Filter α} [l.NeBot]
    {t : Fin 5 → ℝ} (ht : Function.Injective t) (hp : ∀ i, 0 < t i)
    {s : ℕ} (hs : 4 ≤ s) {C : ℝ} (hc : C ≠ 0)
    (M : α → Matrix (Fin 5) (Fin 5) ℝ)
    (lim : ∀ i j, Tendsto (fun u => M u i j) l (𝓝 (C * (t i + (t j)⁻¹)^s))) :
    ∀ᶠ u in l, (M u).det ≠ 0 := by
  let A := Matrix.of fun i j => C * (t i + (t j)⁻¹)^s
  have H : Tendsto M l (𝓝 A) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => lim i j
  have E : (Matrix.of fun i j => ((t j)^s / C) * A i j) = gramPower t s := by
    ext i j
    simp only [A,Matrix.of_apply,gramPower]
    have hn := (hp j).ne'
    rw [← mul_assoc,div_mul_cancel₀ _ hc,← mul_pow,mul_add,mul_inv_cancel₀ hn,mul_comm (t j) (t i)]
  have hn : A.det ≠ 0 := by
    intro he
    apply gram_det ht (show 5 ≤ s+1 by omega)
    rw [← E,Matrix.det_mul_row,he,mul_zero]
  have cont : Continuous (fun B : Matrix (Fin 5) (Fin 5) ℝ => B.det) :=
    continuous_id.matrix_det
  exact (cont.continuousAt.tendsto.comp H).eventually (isOpen_ne.mem_nhds hn)

#print axioms missed_rank
end Extraction
