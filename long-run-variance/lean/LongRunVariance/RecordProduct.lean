import LongRunVariance.GoodProduct
import LongRunVariance.InteriorTest
import LongRunVariance.DependentProduct

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset

structure Jump (R N L : ℝ) where
  m : ℕ
  n : ℕ
  left : Interior R N L m
  right : Interior R N L n
  rise : ℤ

variable {R N L C T η : ℝ} {A : ℤ → ℝ} {n k : ℕ}

abbrev Jump.Input (j : Jump R N L) := (Fin j.m → ℤ) × (Fin j.n → ℤ)
def Jump.term (j : Jump R N L) (A : ℤ → ℝ) (T : ℝ) := jumpTerm A T j.rise j.left j.right
def Jump.test (j : Jump R N L) (ht : 1 ≤ T) := jumpTest ht j.rise j.left j.right

def recordPoint (η T N L : ℝ) (A : ℤ → ℝ) (s : Fin (n+1) → ℤ) (y : Label n)
    (f : Free y.1.val) :=
  expanded η A (broad T) (rawEdge N L) s y.1.val
    ((recordEquiv y.1.val s y.1.property).symm (y.2,f))

def SplitRecord (R η T N L : ℝ) (A : ℤ → ℝ) (s : Fin (n+1) → ℤ) (y : Label n) :=
  ∃ (k : ℕ) (js : Fin k → Jump R N L) (e : (∀ i, (js i).Input) ≃ Free y.1.val),
    (∑ i, ((js i).m+(js i).n)) ≤ n+1 ∧
    ∀ v, recordPoint η T N L A s y (e v) =
      comparison η T N L s y * ∏ i, (js i).term A T (v i)

theorem record_product (hr : 0 < R) (hn : 0 ≤ N) (strip : Strip (onOdd A) R C)
    (ht : 1 ≤ T) (s : Fin (n+1) → ℤ) (y : Label n)
    (split : SplitRecord R η T N L A s y) :
    ProductForm (n+1) T L hr hn strip (comparison η T N L s y)
      (actualWeight η A (broad T) (rawEdge N L) s y) := by
  obtain ⟨k,js,e,len,eq⟩ := split
  refine ⟨k,fun i => (js i).test ht,len,?_⟩
  have g := dependent_product (fun i => (js i).Input) (fun i => (js i).term A T)
    (fun i => ((js i).test ht).value hr hn strip L |>.re)
    (fun i => interior_test hr hn strip ht (js i).rise (js i).left (js i).right)
  have f : HasSum (recordPoint η T N L A s y)
      (comparison η T N L s y * ∏ i, (((js i).test ht).value hr hn strip L).re) :=
    e.hasSum_iff.mp ((g.mul_left _).congr_fun eq)
  rw [actualWeight,sum_free _ _ _ _ _ _ y.1.property]
  exact f.tsum_eq

#print axioms record_product
end
end LongRunVariance.Symbol.Propagation
