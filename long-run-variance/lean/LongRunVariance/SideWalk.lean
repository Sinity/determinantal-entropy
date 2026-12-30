import LongRunVariance.CutWeight
import LongRunVariance.CutSelect

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {m : ℕ} {R N L : ℝ} {u : ℤ} {z : Fin m → ℝ}

def SideGood (R N L : ℝ) (u : ℤ) (z : Fin m → ℝ) :=
  ∀ i, |tilt (scores N L ((u:ℝ)/2) z) i| ≤ 1/(4*R)

def sideLog (N L : ℝ) (u : ℤ) (z : Fin m → ℝ) :=
  ∑ i, logEdge N L (z i) ((u:ℝ)/2)

lemma side_walk (A : ℤ → ℝ) (N L : ℝ) (u : ℤ) (z : Fin m → ℝ) (v : Fin m → ℤ) :
    walkWeight A N L (padData z) u v =
      exp (sideLog N L u z) * interiorTerm A N L ((u:ℝ)/2) z v := by
  have e (i : Fin m) : (pathAt u v (i.val+1):ℝ)/2 = (u:ℝ)/2+heightDelta v i := by
    rw [pathAt,running_odd,Int.cast_add,add_div,odd_prefix]
  simp only [walkWeight,e,padData,dif_pos (Fin.isLt _),Fin.eta,siteLog,interiorTerm,
    edgeFactor,prod_mul_distrib,← Real.exp_sum,sum_sub_distrib,sideLog]
  rw [mul_left_comm,← exp_add]
  ring_nf

def noSteps (R N L : ℝ) : Interior R N L 0 :=
  ⟨0,Fin.elim0,fun i => Fin.elim0 i⟩

lemma no_steps (A : ℤ → ℝ) (R N L : ℝ) (d : ℤ) (f : ℤ → ℝ) :
    (∑' v : Fin 0 → ℤ, (noSteps R N L).term A v *
      f (d+displacement (oddSteps v))) = f d := by
  rw [tsum_fintype, Fintype.sum_unique]
  simp [Interior.term,interiorTerm,displacement]

#print axioms side_walk
#print axioms no_steps
end
end LongRunVariance.Symbol.Propagation
