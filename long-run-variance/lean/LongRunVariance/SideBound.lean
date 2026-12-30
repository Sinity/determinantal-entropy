import LongRunVariance.SideClass
import LongRunVariance.RunCounts

namespace LongRunVariance.Symbol.Propagation.SideClass
noncomputable section
open Real Finset
variable {m : ℕ} {R N L C D : ℝ} {u : ℤ} {z : Fin m → ℝ} {A : ℤ → ℝ}

def pieces : SideClass R N L u z → List Piece
  | .free _ => []
  | .fixed _ p => p.val

def travel (c : SideClass R N L u z) :=
  (c.pieces.map fun p => |(p.delta:ℝ)|/2).sum

def logAt (N L : ℝ) (z : ℕ → Option ℝ) (p : Piece) :=
  ∑ i : Fin p.len, siteLog N L ((p.level:ℝ)/2) (z (p.start+i.val))

def base : SideClass R N L u z → ℝ
  | .free _ => sideLog N L u z
  | .fixed _ p => (p.val.map (logAt N L (padData z))).sum

lemma sum_get (ps : List Piece) (f : Piece → ℝ) :
    (∑ i, f (ps.get i)) = (ps.map f).sum := by
  rw [← List.sum_ofFn,← Function.comp_def,← List.map_ofFn,List.ofFn_get]

theorem scale_bound (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (hd : 0 ≤ D) (strip : Strip (onOdd A) R (exp D)) (c : SideClass R N L u z) :
    |c.scale hr hn hl le A| ≤ exp (c.base + m*D - c.travel/(2*R)) := by
  cases c with
  | free g =>
    simp only [scale,abs_of_pos (exp_pos _),base,travel,pieces,List.map_nil,List.sum_nil,
      zero_div,sub_zero,exp_le_exp]
    exact le_add_of_nonneg_right (by positivity)
  | fixed g p =>
    have b := pieces_controlled (z := padData z) hr hn hl le p.property
    have e : (∑ i, (readSegment b i).startLog) = (p.val.map (logAt N L (padData z))).sum :=
      sum_get p.val (logAt N L (padData z))
    apply (cut_bound hr hn (exp_pos _).le strip p.property b).trans_eq
    rw [e,sum_get p.val (fun q => |(q.delta:ℝ)|/2),← exp_nat_mul,← exp_add,← exp_add]
    simp only [base,travel,pieces,neg_div,sub_eq_add_neg,add_assoc]

#print axioms scale_bound
end
end LongRunVariance.Symbol.Propagation.SideClass
