import LongRunVariance.RecordEquiv

noncomputable section
namespace LongRunVariance.Symbol
open Finset
variable {n : ℕ}

def contribution (η : ℝ) (A b p : ℤ → ℝ) (s : Fin (n+1) → ℤ)
    (J : Mask n) (r : Levels J) :=
  fiberMass (expanded η A b p s J) (record J) r

theorem sum_records (η : ℝ) {A b p : ℤ → ℝ} (ha : Summable A) (hb : Summable b)
    (hp : Summable p) (s : Fin (n+1) → ℤ) :
    pathMass (mix η A b) p s = ∑ J : Mask n, ∑' r, contribution η A b p s J r := by
  rw [expand_path η ha hb hp]
  exact sum_congr rfl fun J _ =>
    ((expanded_sum η ha hb hp s J).hasSum.tsum_fiberwise (record J)).tsum_eq.symm

def onRecord (J : Mask n) (s : Fin (n+1) → ℤ) (hj : (jumps J).Nonempty) (r : Levels J) :
    Free J ≃ ((record J : compatible s → Levels J) ⁻¹' {r}) where
  toFun f := ⟨(recordEquiv J s hj).symm (r,f),by
    exact congrArg Prod.fst ((recordEquiv J s hj).apply_symm_apply (r,f))⟩
  invFun v := readFree J v.val
  left_inv f := congrArg Prod.snd ((recordEquiv J s hj).apply_symm_apply (r,f))
  right_inv v := by
    apply Subtype.ext
    have e : record J v.val = r := v.property
    change (recordEquiv J s hj).symm (r,readFree J v.val) = v.val
    exact (congrArg (fun a => (recordEquiv J s hj).symm (a,readFree J v.val)) e.symm).trans
      ((recordEquiv J s hj).symm_apply_apply v.val)

theorem sum_free (η : ℝ) (A b p : ℤ → ℝ) (s : Fin (n+1) → ℤ)
    (J : Mask n) (hj : (jumps J).Nonempty) (r : Levels J) :
    contribution η A b p s J r =
      ∑' f : Free J, expanded η A b p s J ((recordEquiv J s hj).symm (r,f)) :=
  ((onRecord J s hj r).tsum_eq (fun v => expanded η A b p s J v.val)).symm

#print axioms sum_records
#print axioms sum_free
end LongRunVariance.Symbol
