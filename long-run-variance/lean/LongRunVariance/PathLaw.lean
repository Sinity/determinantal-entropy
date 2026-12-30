import LongRunVariance.Blocks

noncomputable section
namespace LongRunVariance.Symbol
open MeasureTheory Finset
open scoped Classical
variable {I : Type} [Fintype I] (B : Symbol)

/-- e j is a coordinate direction, indexed by a natural number for use
in range products. -/
def basis (n j : ℕ) : Fin n → ℝ := fun i => if i.val = j then 1 else 0

/-- Characteristic function in Proposition path for n+1 sites and n
internal edges. There are no boundary edges in this hypothesis. -/
def Internal (n : ℕ) :=
  HasLaw (I := Fin (n+1)) (fun L =>
    (∏ j ∈ range n, B.q (L (basis (n+1) j)) *
       B.p (L (basis (n+1) j) - L (basis (n+1) (j+1)))) *
    B.q (L (basis (n+1) n)))

def Edge :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ L : StrongDual ℝ ℝ, charFunDual μ L = B.p (L 1)

def place (n : ℕ) (s : I → ℤ) (a : ℤ) : (Fin n → ℝ) →L[ℝ] (I → ℝ) :=
  ∑ i : Fin n, (ContinuousLinearMap.proj i).smulRight (atSite s (a+i.val))

lemma place_basis (n : ℕ) (s : I → ℤ) (a : ℤ) (j : ℕ) (hj : j < n) :
    place n s a (basis n j) = atSite s (a+j) := by
  simp only [place,sum_apply]
  rw [sum_eq_single (⟨j,hj⟩ : Fin n)]
  · simp [basis]
  · intro i _ ne
    have e : i.val ≠ j := fun eq => ne (Fin.ext eq)
    simp [basis,e]
  · simp

lemma edge_factor (edge : B.Edge) (s : I → ℤ) (k : ℤ) :
    HasLaw (fun L => B.p (L (atSite s k) - L (atSite s (k+1)))) := by
  obtain ⟨μ,hμ,h⟩ := edge
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight (atSite s k - atSite s (k+1))
  refine ⟨μ.map T,(Measure.isProbabilityMeasure_map_iff T.measurable.aemeasurable).mpr hμ,?_⟩
  intro L
  rw [charFunDual_map,h]
  simp [T]

theorem block_of_internal {n : ℕ} (h : B.Internal n) (edge : B.Edge) : B.Block (n+1) := by
  intro I fi s a
  obtain ⟨μ,hμ,g⟩ := h
  let T := place (n+1) s a
  have int : HasLaw (fun L =>
      (∏ j ∈ range n, B.factor s L (a+j)) * B.q (L (atSite s (a+n)))) := by
    refine ⟨μ.map T,(Measure.isProbabilityMeasure_map_iff T.measurable.aemeasurable).mpr hμ,?_⟩
    intro L
    rw [charFunDual_map,g]
    simp only [ContinuousLinearMap.comp_apply,T,place_basis _ _ _ n (Nat.lt_succ_self _)]
    congr 1
    apply prod_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [place_basis _ _ _ j (by omega),place_basis _ _ _ (j+1) (by omega)]
    simp [factor,add_assoc]
  simp only [prod_range_succ,factor,← mul_assoc]
  exact int.mul (B.edge_factor edge s (a+n))

theorem positive_of_path {n : ℕ} (h : B.Internal n) (edge : B.Edge) : B.Positive :=
  B.positive_of_block (Nat.succ_pos n) (B.block_of_internal h edge)

#print axioms positive_of_path
end LongRunVariance.Symbol
