import Extraction.GapFactor

noncomputable section
namespace Extraction
open MeasureTheory Set Matrix Filter Topology
variable {r : ℕ}

lemma weight_zero (z : Tuple r) (hz : z ∉ Icc (0 : Tuple r) 1) :
    clusterWeight (innerRanks 0 1 z) = 0 := by
  apply if_neg
  intro h
  have g := ((inner_order _ _ _).mp h).2.2
  exact hz ⟨fun i => (g i).1.le,fun i => (g i).2.le⟩

lemma weight_positive (z : Tuple r) (hz : z ∈ pack r (Ioo 0 1)) :
    0 < clusterWeight (innerRanks 0 1 z) := by
  have h := (inner_order 0 1 z).mpr ⟨zero_lt_one,hz⟩
  rw [clusterWeight,ordered,if_pos h,density,Finset.prod_const_one,mul_one]
  exact sq_pos_of_ne_zero (det_vandermonde_ne_zero_iff.mpr h.injective)

lemma box_inner (z : Tuple r) (hz : z ∈ Icc (0 : Tuple r) 1) (i) :
    innerRanks 0 1 z i ∈ Icc (0 : ℝ) 1 := by
  rw [innerRanks,Fin.snoc_eq_append]
  refine cons_all (P := fun t => t ∈ Icc (0 : ℝ) 1) ⟨le_rfl,zero_le_one⟩
    (append_all (P := fun t => t ∈ Icc (0 : ℝ) 1) (fun j => ⟨hz.1 j,hz.2 j⟩) ?_) i
  intro j
  rw [show j = 0 by omega]
  exact ⟨zero_le_one,le_rfl⟩

lemma stretch_between {x y t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    (y-x)*t+x ∈ uIcc x y := by
  rcases le_total x y with g|g
  · rw [uIcc_of_le g]
    constructor <;> nlinarith [h.1,h.2]
  rw [uIcc_of_ge g]
  constructor <;> nlinarith [h.1,h.2]

lemma unit_positive (r : ℕ) :
    0 < ∫ z : Tuple r, clusterWeight (innerRanks 0 1 z) := by
  have int : Integrable (fun z : Tuple r => clusterWeight (innerRanks 0 1 z)) := (weight_continuous r).integrable_of_hasCompactSupport
    (HasCompactSupport.intro' isCompact_Icc isClosed_Icc weight_zero)
  have nn : 0 ≤ (fun z : Tuple r => clusterWeight (innerRanks 0 1 z)) := by
    intro z
    change 0 ≤ clusterWeight _
    unfold clusterWeight ordered density
    split <;> simp [sq_nonneg]
  rw [integral_pos_iff_support_of_nonneg nn int]
  apply lt_of_lt_of_le ((pack_open r isOpen_Ioo).measure_pos volume
    (pack_nonempty r isOpen_Ioo (Set.nonempty_Ioo.mpr (zero_lt_one : (0 : ℝ) < 1))))
  exact measure_mono fun z h => (weight_positive z h).ne'

lemma gap_diagonal (F : Tuple (r+2) → ℝ) (x : ℝ) (h : 0 < F (fun _ => x)) :
    0 < gapFactor F x x := by
  have g (a : Tuple (r+2)) : stretch x x a = fun _ => x := by funext i; simp [stretch]
  unfold gapFactor
  simp_rw [g,integral_mul_const]
  exact mul_pos (unit_positive r) h

#print axioms gap_diagonal
end Extraction
