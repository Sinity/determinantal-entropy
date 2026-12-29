import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Laws on zero-one configurations and their all-one probabilities -/

open MeasureTheory ProbabilityTheory

namespace Renewal

section general
variable {ι : Type*}

/-- Configurations with a one at every site of `S`. -/
def ones (S : Finset ι) : Set (ι → Bool) := {x | ∀ i ∈ S, x i = true}

@[simp] lemma mem_ones {S : Finset ι} {x : ι → Bool} : x ∈ ones S ↔ ∀ i ∈ S, x i = true := Iff.rfl

lemma measurableSet_ones (S : Finset ι) : MeasurableSet (ones S) := by
  have : ones S = ⋂ i ∈ S, (fun x : ι → Bool => x i) ⁻¹' {true} := by ext x; simp [ones]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ => measurable_pi_apply i (measurableSet_singleton _)

lemma ones_inter [DecidableEq ι] (S T : Finset ι) : ones S ∩ ones T = ones (S ∪ T) := by
  ext x
  simp only [Set.mem_inter_iff, mem_ones, Finset.mem_union]
  exact ⟨fun h i hi => hi.elim (h.1 i) (h.2 i), fun h => ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩⟩

lemma isPiSystem_ones : IsPiSystem (Set.range (ones : Finset ι → Set (ι → Bool))) := by
  classical
  rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ _
  exact ⟨S ∪ T, (ones_inter S T).symm⟩

lemma generateFrom_ones :
    (MeasurableSpace.pi : MeasurableSpace (ι → Bool)) =
      MeasurableSpace.generateFrom (Set.range ones) := by
  refine le_antisymm (iSup_le fun i => ?_) (MeasurableSpace.generateFrom_le ?_)
  · refine Measurable.comap_le (@measurable_to_bool _ (MeasurableSpace.generateFrom _) _ ?_)
    refine MeasurableSpace.measurableSet_generateFrom ⟨{i}, ?_⟩
    ext x; simp
  · rintro _ ⟨S, rfl⟩
    exact measurableSet_ones S

/-- All-one probabilities determine the law. -/
theorem ext_ones {μ ν : Measure (ι → Bool)} [IsFiniteMeasure μ]
    (h : ∀ S : Finset ι, μ (ones S) = ν (ones S)) : μ = ν := by
  refine ext_of_generate_finite _ generateFrom_ones isPiSystem_ones ?_ ?_
  · rintro _ ⟨S, rfl⟩; exact h S
  · have := h ∅
    simpa [ones] using this

/-- Independence of two families of bits from product all-one probabilities. -/
theorem indepFun_ones {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ι → Bool} {Z : Ω → κ → Bool} (hY : Measurable Y) (hZ : Measurable Z)
    (h : ∀ (S : Finset ι) (T : Finset κ),
      μ (Y ⁻¹' ones S ∩ Z ⁻¹' ones T) = μ (Y ⁻¹' ones S) * μ (Z ⁻¹' ones T)) :
    IndepFun Y Z μ := by
  refine IndepSets.indep hY.comap_le hZ.comap_le (isPiSystem_ones.comap Y) (isPiSystem_ones.comap Z)
    ?_ ?_ ?_
  · rw [generateFrom_ones, MeasurableSpace.comap_generateFrom]
    rfl
  · rw [generateFrom_ones, MeasurableSpace.comap_generateFrom]
    rfl
  · rw [IndepSets_iff]
    rintro _ _ ⟨_, ⟨S, rfl⟩, rfl⟩ ⟨_, ⟨T, rfl⟩, rfl⟩
    exact h S T

end general

/-! ## The moments of the paper -/

/-- Contribution of site `i`: the next site of `S` is at distance one, two or more. -/
def factor (a p : ℝ) (S : Finset ℤ) (i : ℤ) : ℝ :=
  if i + 1 ∈ S then 0 else if i + 2 ∈ S then a else p

/-- Equation (1) of the paper: the density times the product of `u` over successive spacings. -/
def moment (a p : ℝ) (S : Finset ℤ) : ℝ := ∏ i ∈ S, factor a p S i

variable {a p : ℝ}

@[simp] lemma moment_empty : moment a p ∅ = 1 := by simp [moment]

lemma moment_union {S T : Finset ℤ} (h : ∀ s ∈ S, ∀ t ∈ T, 3 ≤ |s - t|) :
    moment a p (S ∪ T) = moment a p S * moment a p T := by
  have d : Disjoint S T := Finset.disjoint_left.mpr fun i hs ht => by
    have := h i hs i ht
    simp at this
  unfold moment
  rw [Finset.prod_union d]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have h1 : i + 1 ∉ T := fun ht => by have := h i hi _ ht; rw [show i - (i+1) = -1 by ring] at this; norm_num at this
    have h2 : i + 2 ∉ T := fun ht => by have := h i hi _ ht; rw [show i - (i+2) = -2 by ring] at this; norm_num at this
    simp [factor, h1, h2]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have h1 : i + 1 ∉ S := fun hs => by have := h _ hs i hi; rw [show i+1-i = 1 by ring] at this; norm_num at this
    have h2 : i + 2 ∉ S := fun hs => by have := h _ hs i hi; rw [show i+2-i = 2 by ring] at this; norm_num at this
    simp [factor, h1, h2]

lemma moment_insert {S : Finset ℤ} {i : ℤ} (h : ∀ s ∈ S, i < s) :
    moment a p (insert i S) = factor a p S i * moment a p S := by
  have hi : i ∉ S := fun hs => (h i hs).false
  unfold moment
  rw [Finset.prod_insert hi]
  congr 1
  · simp [factor]
  · refine Finset.prod_congr rfl fun s hs => ?_
    have := h s hs
    have h1 : s + 1 ≠ i := by omega
    have h2 : s + 2 ≠ i := by omega
    simp [factor, h1, h2]

/-- Translation of a finite set of sites. -/
def translate (k : ℤ) (S : Finset ℤ) : Finset ℤ := S.map (addRightEmbedding k)

@[simp] lemma mem_translate {k i : ℤ} {S : Finset ℤ} : i ∈ translate k S ↔ i - k ∈ S := by
  simp only [translate, Finset.mem_map, addRightEmbedding_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩; simpa using hj
  · exact fun h => ⟨_, h, by ring⟩

lemma moment_translate (k : ℤ) (S : Finset ℤ) : moment a p (translate k S) = moment a p S := by
  unfold moment
  rw [translate, Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e (j : ℤ) : i + k + j ∈ S.map (addRightEmbedding k) ↔ i + j ∈ S := by
    have := @mem_translate k (i + k + j) S
    rw [translate] at this
    rw [this]; ring_nf
  simp only [factor, addRightEmbedding_apply, e]

end Renewal
