import Extraction.Residual
import Extraction.RankIntegral

noncomputable section
namespace Extraction
open MeasureTheory Matrix Finset Filter Topology
open scoped Classical
variable {m n : ℕ}

/-- The first d exterior ranks lie to the left of the colliding cluster. -/
def Fits (d : ℕ) (a : Tuple m) (b : Tuple n) : Prop :=
  StrictMono b ∧ ∀ i j, if j.val < d then b j < a i else a i < b j

def outside (d : ℕ) (w : ℝ → ℝ) (a : Tuple m) (b : Tuple n) :=
  if Fits d a b then residual w a b else 0

lemma outside_bound (d : ℕ) (w : ℝ → ℝ) (a : Tuple m) (b : Tuple n) :
    ‖outside d w a b‖ ≤ (∏ i, tailWeight (2*n) w (a i)) *
      ∏ j, tailWeight (2*(m+n-1)) w (b j) := by
  apply le_trans _ (residual_bound w a b)
  unfold outside
  split <;> simp

lemma outside_at (d : ℕ) (w : ℝ → ℝ) (a : Tuple m) (b : Tuple n)
    (hw : ∀ i, ContinuousAt w (a i)) : ContinuousAt (fun v => outside d w v b) a := by
  have g : ContinuousAt (fun v => residual w v b) a := by
    unfold residual links
    have h : ContinuousAt (fun v : Tuple m => ∏ i, w (v i)) a :=
      tendsto_finsetProd _ fun i _ => (hw i).tendsto.comp (continuous_apply i).continuousAt
    refine ContinuousAt.mul ?_ h
    exact continuousAt_const.mul ((show ContinuousAt (fun v : Tuple m => links v b) a from
      tendsto_finsetProd _ fun i _ => tendsto_finsetProd _ fun j _ =>
        (continuousAt_const.sub (continuous_apply i).continuousAt)).pow 2)
  by_cases zero : residual w a b = 0
  · have z : outside d w a b = 0 := by simp [outside,zero]
    change Tendsto _ (𝓝 a) (𝓝 (outside d w a b))
    rw [z]
    have h := g.tendsto
    rw [zero] at h
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp h)
    intro v
    unfold outside
    split <;> simp
  have ne (i j) : b j ≠ a i := by
    intro e
    have t : links a b = 0 := prod_eq_zero (mem_univ i)
      (prod_eq_zero (mem_univ j) (sub_eq_zero.mpr e))
    exact zero (by simp [residual,t])
  have ev : ∀ᶠ v : Tuple m in 𝓝 a, ∀ i j, (b j < v i ↔ b j < a i) ∧ (v i < b j ↔ a i < b j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rcases (ne i j).lt_or_gt with h|h
    · filter_upwards [(continuous_apply i).continuousAt.eventually (lt_mem_nhds h)] with v hv
      exact ⟨iff_of_true hv h,iff_of_false (not_lt.mpr hv.le) (not_lt.mpr h.le)⟩
    · filter_upwards [(continuous_apply i).continuousAt.eventually (gt_mem_nhds h)] with v hv
      exact ⟨iff_of_false (not_lt.mpr hv.le) (not_lt.mpr h.le),iff_of_true hv h⟩
  have q : ∀ᶠ v in 𝓝 a, Fits d v b ↔ Fits d a b := by
    filter_upwards [ev] with v hv
    refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j => ?_
    split
    · exact (hv i j).1
    · exact (hv i j).2
  have ct : ContinuousAt (fun v => if Fits d a b then residual w v b else 0) a := by
    by_cases h : Fits d a b
    · simpa only [h,if_true] using g
    simp only [h,if_false]
    exact continuousAt_const
  apply ct.congr
  filter_upwards [q] with v hv
  simp only [outside,hv]

#print axioms outside_at
end Extraction
