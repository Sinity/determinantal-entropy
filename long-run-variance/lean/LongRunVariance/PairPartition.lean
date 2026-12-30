import LongRunVariance.PairFiber

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
variable {m n : ℕ} {R N L C T : ℝ} {u v : ℤ} {z : Fin m → ℝ} {y : Fin n → ℝ} {A : ℤ → ℝ}

def pairPath (A : ℤ → ℝ) (N L T : ℝ) (r u v : ℤ) (z : Fin m → ℝ) (y : Fin n → ℝ)
    (p : (Fin m → ℤ) × (Fin n → ℤ)) :=
  sidePath A N L u z p.1 * sidePath A N L v y p.2 *
    jumpRatio T r (displacement (oddSteps p.1)) (displacement (oddSteps p.2))

def pairValue (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (strip : Strip (onOdd A) R C) (ht : 1 ≤ T) (r : ℤ)
    (p : SideClass R N L u z × SideClass R N L v y) :=
  p.1.scale hr hn hl le A * p.2.scale hr hn hl le A *
    (jumpRatio T r p.1.offset p.2.offset *
      ((jumpTest ht (shiftedRise r p.1 p.2) p.1.residual p.2.residual).value hr hn strip L).re)

def productFiber {α β γ δ : Type} (f : α → γ) (g : β → δ) (i : γ) (j : δ) :
    (↥(f ⁻¹' {i}) × ↥(g ⁻¹' {j})) ≃ ↥((Prod.map f g) ⁻¹' {(i,j)}) where
  toFun p := ⟨(p.1.val,p.2.val),Prod.ext (show f p.1.val = i from p.1.property)
    (show g p.2.val = j from p.2.property)⟩
  invFun p := (⟨p.val.1,congrArg Prod.fst (show Prod.map f g p.val = (i,j) from p.property)⟩,
    ⟨p.val.2,congrArg Prod.snd (show Prod.map f g p.val = (i,j) from p.property)⟩)
  left_inv _ := rfl
  right_inv _ := rfl

theorem pair_partition (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (hc : 0 ≤ C) (ha : Summable A) (strip : Strip (onOdd A) R C) (ht : 1 ≤ T) (r u v : ℤ)
    (z : Fin m → ℝ) (y : Fin n → ℝ) :
    HasSum (pairValue (u := u) (v := v) (z := z) (y := y) hr hn hl le strip ht r)
      (∑' p, pairPath A N L T r u v z y p) := by
  let f := classifySide hr N L u z
  let g := classifySide hr N L v y
  have sm : Summable (pairPath A N L T r u v z y) :=
    pair_finite (walk_weight_sum ha hn L (padData z) u m)
      (walk_weight_sum ha hn L (padData y) v n) (fun i => displacement (oddSteps i))
      (fun j => displacement (oddSteps j)) ht r
  refine (sm.hasSum.tsum_fiberwise (Prod.map f g)).congr_fun ?_
  rintro ⟨c,d⟩
  rw [← (productFiber f g c d).tsum_eq]
  exact (pair_fiber hr hn hl le hc ha strip ht r c d).symm

#print axioms pair_partition
end
end LongRunVariance.Symbol.Propagation
