import LongRunVariance.CutChoice
import LongRunVariance.CutSum

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped Classical
variable {τ R N L C : ℝ} {z : ℕ → Option ℝ} {m : ℕ} {u : ℤ} {A : ℤ → ℝ}

lemma walk_weight_sum (ha : Summable A) (hn : 0 ≤ N) (L : ℝ) (z : ℕ → Option ℝ)
    (u : ℤ) (m : ℕ) : Summable (walkWeight (m := m) A N L z u) := by
  apply Summable.of_norm_bounded (tensor_real (fun _ : Fin m => fun k : ℤ => |A k|) (fun _ => ha.abs))
  intro v
  rw [walkWeight,Real.norm_eq_abs,abs_prod]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i _
  rw [abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [exp_le_one_iff]
  cases z i.val with
  | none => exact le_rfl
  | some d => exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) (log_nonneg (one_le_cosh _))

lemma cut_fiber_mass (hr : 0 < R) (hn : 0 ≤ N) (hc : 0 ≤ C) (ht : 0 < τ)
    (strip : Strip (onOdd A) R C) (p : Cuts τ (scoreAtLevel N L z) m u)
    (b : ∀ q ∈ p.val, PieceControlled R (scoreAtLevel N L z) q) :
    fiberMass (walkWeight (m := m) A N L z u) (chooseCuts ht (scoreAtLevel N L z) u) p =
      cutValue A b := by
  rw [fiberMass,_root_.tsum_subtype _ (walkWeight (m := m) A N L z u)]
  refine Eq.trans ?_ (cut_sum hr hn hc strip p.property b).tsum_eq
  apply tsum_congr
  intro v
  simp only [Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,choose_iff,cutWeight]

theorem cut_partition (hr : 0 < R) (hn : 0 ≤ N) (hc : 0 ≤ C) (ht : 0 < τ)
    (ha : Summable A) (strip : Strip (onOdd A) R C)
    (b : ∀ p : Cuts τ (scoreAtLevel N L z) m u,
      ∀ q ∈ p.val, PieceControlled R (scoreAtLevel N L z) q) :
    HasSum (fun p => cutValue A (b p)) (∑' v : Fin m → ℤ, walkWeight A N L z u v) := by
  have g := (walk_weight_sum ha hn L z u m).hasSum.tsum_fiberwise
    (chooseCuts ht (scoreAtLevel N L z) u)
  exact g.congr_fun fun p => (cut_fiber_mass hr hn hc ht strip p (b p)).symm

#print axioms cut_partition
end
end LongRunVariance.Symbol.Propagation
