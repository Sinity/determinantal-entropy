import LongRunVariance.Symbol

noncomputable section
namespace LongRunVariance.Symbol
open MeasureTheory Finset
open scoped Classical
variable {I : Type} [Fintype I]

def HasLaw (f : StrongDual ℝ (I → ℝ) → ℂ) : Prop :=
  ∃ μ : Measure (I → ℝ), IsProbabilityMeasure μ ∧ ∀ L, charFunDual μ L = f L

lemma HasLaw.mul {f g : StrongDual ℝ (I → ℝ) → ℂ} (hf : HasLaw f) (hg : HasLaw g) :
    HasLaw (fun L => f L * g L) := by
  obtain ⟨μ,hμ,a⟩ := hf
  obtain ⟨ν,hν,b⟩ := hg
  let add : (I → ℝ) × (I → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _
  refine ⟨(μ.prod ν).map add,(Measure.isProbabilityMeasure_map_iff add.measurable.aemeasurable).mpr inferInstance,?_⟩
  intro L
  rw [charFunDual_map,charFunDual_prod,a,b]
  have e : (L.comp add).comp (.inl ℝ (I → ℝ) (I → ℝ)) = L := by
    ext x; simp [add]
  have d : (L.comp add).comp (.inr ℝ (I → ℝ) (I → ℝ)) = L := by
    ext x; simp [add]
  rw [e,d]

variable (B : Symbol)

/-- Output of one n-site block including its right boundary edge.
The external edge contributes with opposite signs at the two ends of
that edge. The finite list s can use either, both, or neither endpoint. -/
def Block (n : ℕ) :=
  ∀ {I : Type} [Fintype I] (s : I → ℤ) (a : ℤ),
    HasLaw (fun L => ∏ j ∈ range n, B.factor s L (a+j))

lemma tile {n : ℕ} (h : B.Block n) (s : I → ℤ) (a : ℤ) (m : ℕ) :
    HasLaw (fun L => ∏ j ∈ range (m*n), B.factor s L (a+j)) := by
  induction m with
  | zero =>
    refine ⟨Measure.dirac 0,inferInstance,?_⟩
    intro L
    simp
  | succ m ih =>
    have g := ih.mul (h s (a+(m*n:ℕ)))
    simp only [Nat.succ_mul,prod_range_add,Nat.cast_add,← add_assoc]
    exact g

theorem positive_of_block {n : ℕ} (hn : 0 < n) (h : B.Block n) : B.Positive := by
  intro I fi s
  obtain ⟨a,ha⟩ := (sites s).finite_toSet.bddBelow
  obtain ⟨b,hb⟩ := (sites s).finite_toSet.bddAbove
  let m := (b-a).toNat+1
  obtain ⟨μ,hμ,g⟩ := B.tile h s a m
  refine ⟨μ,hμ,?_⟩
  intro L
  rw [g]
  let e (j : ℕ) : ℤ := a+j
  have he : Function.Injective e := by
    intro i j hij
    unfold e at hij
    omega
  have sub : sites s ⊆ (range (m*n)).image e := by
    intro k hk
    have l : a ≤ k := ha hk
    have u : k ≤ b := hb hk
    have size : m ≤ m*n := Nat.le_mul_of_pos_right _ hn
    exact mem_image.mpr ⟨(k-a).toNat,mem_range.mpr (by unfold m at *; omega),by unfold e; omega⟩
  symm
  rw [prod_subset sub (fun k _ hk => B.trivial_factor s L hk),prod_image he.injOn]

#print axioms positive_of_block
end LongRunVariance.Symbol
