import Extraction.Inner

noncomputable section
namespace Extraction
open MeasureTheory Set Matrix Filter Topology
variable {r : ℕ}

def clusterWeight (a : Tuple (r+2)) := ordered (fun _ => 1) a

def gapMass (F : Tuple (r+2) → ℝ) (x y : ℝ) :=
  ∫ z : Tuple r, clusterWeight (innerRanks x y z) * F (innerRanks x y z)

def gapFactor (F : Tuple (r+2) → ℝ) (x y : ℝ) :=
  ∫ z : Tuple r, clusterWeight (innerRanks 0 1 z) * F (stretch x y (innerRanks 0 1 z))

lemma weight_scale (a : Tuple (r+2)) {x y : ℝ} (h : x < y) :
    clusterWeight (stretch x y a) = (y-x)^((r+2)*(r+1)) * clusterWeight a := by
  have g : StrictMono (stretch x y a) ↔ StrictMono a := by
    constructor
    · intro p i j hij
      exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_right (p hij)) (sub_pos.mpr h).le
    · intro p i j hij
      exact add_lt_add_left (mul_lt_mul_of_pos_left (p hij) (sub_pos.mpr h)) _
  unfold clusterWeight ordered
  by_cases q : StrictMono a
  · rw [if_pos (g.mpr q),if_pos q,density,density]
    unfold stretch
    rw [affine_vandermonde]
    simp
  rw [if_neg (mt g.mp q),if_neg q,mul_zero]

theorem gap_scale (F : Tuple (r+2) → ℝ) {x y : ℝ} (h : x < y) :
    gapMass F x y = (y-x)^((r+2)*(r+1)+r) * gapFactor F x y := by
  rw [gapMass,stretch_integral x y h,gapFactor,pow_add]
  simp_rw [stretch_inner,weight_scale _ h,mul_assoc]
  rw [integral_const_mul]
  ring

lemma inner_continuous (x y : ℝ) (r : ℕ) :
    Continuous (fun z : Tuple r => innerRanks x y z) := by
  apply continuous_pi
  intro i
  induction i using Fin.cases with
  | zero => simp only [innerRanks,Fin.cons_zero]; exact continuous_const
  | succ i =>
    simp only [innerRanks,Fin.cons_succ]
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact continuous_const
    | cast i => simp only [Fin.snoc_castSucc]; exact continuous_apply _

lemma weight_continuous (r : ℕ) :
    Continuous (fun z : Tuple r => clusterWeight (innerRanks 0 1 z)) := by
  rw [continuous_iff_continuousAt]
  intro z
  exact ordered_at _ _ _ (fun i => ((continuous_apply i).comp (inner_continuous 0 1 r)).continuousAt)
    (fun _ => continuousAt_const)

#print axioms gap_scale
#print axioms weight_continuous
end Extraction
