import LongRunVariance.EmptyPlacement

namespace LongRunVariance.Symbol.Propagation.SideClass
noncomputable section
open Real Finset
variable {m n : ℕ} {R N L T : ℝ} {u : ℤ} {z : Fin m → ℝ}

def Realized (n : ℕ) (T : ℝ) (w : ℕ → ℝ) : SideClass R N L u z → Prop
  | .free _ => ∀ i < m, w (i+1) = (u:ℝ)/2
  | .fixed _ p => Placed N L T (1/(100*R)) (padData z) n w p.val

theorem side_gain (hr : 0 < R) (hn : 0 ≤ N) (ht : 1 ≤ T)
    (hs : T*(1/(100*R)) = 1000*N) (hu : 1/(100*R) ≤ N)
    (hl : L^2 = (n+1:ℝ)*T^2) (hm : m ≤ n+1)
    (c : SideClass R N L u z) (w : ℕ → ℝ) (place : c.Realized n T w) :
    900*totalActive (c.code hr)*N ≤ (∑ i, logEdge N L (z i) (w (i.val+1))) - c.base := by
  cases c with
  | free g =>
    change ∀ i < m, w (i+1) = (u:ℝ)/2 at place
    simp only [code,totalActive,List.map_nil,List.sum_nil,Nat.cast_zero,mul_zero,zero_mul,
      base,sideLog,place _ (Fin.isLt _),sub_self,le_refl]
  | fixed g p =>
    have t := run_gain hn ht hs hu (by positivity) hl hm (z := padData z) p.property
      (fixed_bad hr g) w place
    simpa only [code,totalActive,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,CutRun.crossings,dataRun,base,padData,dif_pos (Fin.isLt _),Fin.eta,siteLog] using t

theorem side_motion (hr : 0 < R) (hn : 0 ≤ N) (ht : 1 ≤ T)
    (hs : T*(1/(100*R)) = 1000*N) (hu : 1/(100*R) ≤ N)
    (c : SideClass R N L u z) (w : ℕ → ℝ) (start : w 0 = (u:ℝ)/2)
    (place : c.Realized n T w) :
    motion w 0 m + |w m-(((u+c.offset:ℤ):ℝ)/2)| ≤
      c.travel + 2*c.pieces.length*(T+1) := by
  cases c with
  | free g =>
    change ∀ i < m, w (i+1) = (u:ℝ)/2 at place
    have e (i : ℕ) (hi : i ≤ m) : w i = (u:ℝ)/2 := by
      cases i with
      | zero => exact start
      | succ i => exact place i hi
    have a : motion w 0 m = 0 := by
      apply sum_eq_zero
      intro i hi
      have q := mem_range.mp hi
      rw [zero_add,place i q,e i q.le,sub_self,abs_zero]
    simp [offset,a,e m le_rfl,pieces,travel]
  | fixed g p =>
    have a : Placed N L T (1/(100*R)) (padData z) n w p.val := place
    have b := run_motion (by positivity) p.property w (a.flat hn ht hs hu)
    simpa only [start,zero_add,sub_self,abs_zero,offset,totalDelta,travel,pieces] using b

#print axioms side_gain
#print axioms side_motion
end
end LongRunVariance.Symbol.Propagation.SideClass
