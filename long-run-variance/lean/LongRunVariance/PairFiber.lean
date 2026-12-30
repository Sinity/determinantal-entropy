import LongRunVariance.PairTransport
import LongRunVariance.SideFiber

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
variable {m n : ℕ} {R N L C T : ℝ} {u v : ℤ} {z : Fin m → ℝ} {y : Fin n → ℝ} {A : ℤ → ℝ}

def sidePath (A : ℤ → ℝ) (N L : ℝ) (u : ℤ) (z : Fin m → ℝ) :=
  walkWeight (m := m) A N L (padData z) u

abbrev SideFiber (hr : 0 < R) (c : SideClass R N L u z) :=
  ↥((classifySide hr N L u z) ⁻¹' {c})

def shiftedRise (r : ℤ) (c : SideClass R N L u z) (d : SideClass R N L v y) :=
  r-c.offset+d.offset

lemma shift_ratio (ht : 1 ≤ T) (r i j a b : ℤ) :
    jumpRatio T r (a+i) (b+j) =
    jumpRatio T r a b * jumpRatio T (r-a+b) i j := by
  unfold jumpRatio
  rw [show r-(a+i)+(b+j) = r-a+b-i+j by omega]
  have h := (halfBroad_pos ht (r-a+b)).ne'
  have g := (halfBroad_pos ht r).ne'
  field_simp

theorem pair_fiber (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (hc : 0 ≤ C) (ha : Summable A) (strip : Strip (onOdd A) R C) (ht : 1 ≤ T) (r : ℤ)
    (c : SideClass R N L u z) (d : SideClass R N L v y) :
    (∑' p : SideFiber hr c × SideFiber hr d,
      sidePath A N L u z p.1.val * sidePath A N L v y p.2.val *
        jumpRatio T r (displacement (oddSteps p.1.val)) (displacement (oddSteps p.2.val))) =
    c.scale hr hn hl le A * d.scale hr hn hl le A *
      (jumpRatio T r c.offset d.offset *
      ((jumpTest ht (shiftedRise r c d) c.residual d.residual).value hr hn strip L).re) := by
  let a (i : SideFiber hr c) := displacement (oddSteps i.val)
  let b (i : SideFiber hr d) := displacement (oddSteps i.val)
  let x (i : Fin c.remaining → ℤ) := c.offset + displacement (oddSteps i)
  let w (i : Fin d.remaining → ℤ) := d.offset + displacement (oddSteps i)
  have g := (interior_test hr hn strip ht (shiftedRise r c d) c.residual d.residual).mul_left
    (jumpRatio T r c.offset d.offset)
  have e : HasSum (fun p : (Fin c.remaining → ℤ) × (Fin d.remaining → ℤ) =>
      c.residual.term A p.1 * d.residual.term A p.2 * jumpRatio T r (x p.1) (w p.2))
      (jumpRatio T r c.offset d.offset *
      ((jumpTest ht (shiftedRise r c d) c.residual d.residual).value hr hn strip L).re) := by
    refine g.congr_fun ?_
    intro p
    unfold x w jumpTerm shiftedRise
    rw [shift_ratio ht]
    ring
  have sm := pair_finite ((walk_weight_sum ha hn L (padData z) u m).subtype
    (fun i => i ∈ classifySide hr N L u z ⁻¹' {c}))
    ((walk_weight_sum ha hn L (padData y) v n).subtype
    (fun i => i ∈ classifySide hr N L v y ⁻¹' {d})) a b ht r
  exact (pair_transport _ _ _ _ a b x w _ _ (side_fiber hr hn hl le hc strip c)
    (side_fiber hr hn hl le hc strip d) (jumpRatio T r) sm e.summable).trans
    (congrArg (_ * ·) e.tsum_eq)

#print axioms pair_fiber
end
end LongRunVariance.Symbol.Propagation
