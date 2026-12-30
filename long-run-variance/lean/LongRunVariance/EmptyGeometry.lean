import LongRunVariance.EndMotion
import LongRunVariance.EmptyHeight

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {R N L T : ℝ} {s : Fin (n+1) → ℤ}

lemma empty_log (hr : 0 < R) (T : ℝ) (p : EmptyIndex R N L s) :
    Symbol.likelihood N L s (emptyAssign hr T p).label =
      ∑ i : Fin (n+1), siteLog N L (virtualPath T p (i.val+1)) (padData (observed s) i.val) := by
  rw [Symbol.likelihood,Fin.sum_univ_castSucc (fun i : Fin (n+1) =>
    siteLog N L (virtualPath T p (i.val+1)) (padData (observed s) i.val))]
  simp only [Fin.val_last,padData,Fin.val_castSucc,dif_neg (lt_irrefl n),dif_pos (Fin.isLt _),
    Fin.eta,siteLog,add_zero]
  exact sum_congr rfl fun i _ => congrArg (logEdge N L (observed s i)) (empty_height hr T p i)

theorem empty_geometry (hr : 0 < R) (hn : 0 ≤ N) (ht : 1 ≤ T)
    (hs : T*(1/(100*R)) = 1000*N) (hu : 1/(100*R) ≤ N)
    (hl : L^2 = (n+1:ℝ)*T^2) (p : EmptyIndex R N L s) :
    let a := emptyAssign hr T p
    (∑ i, changeLength (emptySource n) a.label (fun _ => 0)
      (rise a.label.1.val s a.label.2) i) ≤
      groupTravel (emptyCode hr p) + 2*(allDeltas (emptyCode hr p).cuts).length*(T+1) ∧
    900*totalActive (emptyCode hr p).cuts*N ≤
      Symbol.likelihood N L s a.label - emptyBase p := by
  intro a
  have hp : 0 < 1/(100*R) := by positivity
  have place := virtual_placed T p
  constructor
  · have g := run_motion hp p.val.property _ (place.flat hn ht hs hu)
    have e : (p.val.val.map Piece.delta).sum = ending s := p.property.2
    have d : groupTravel (emptyCode hr p) = (p.val.val.map fun q => |(q.delta:ℝ)|/2).sum := by
      rw [empty_travel,SideClass.sum_get p.val.val (fun q => |(q.delta:ℝ)|/2)]
    have l : (allDeltas (emptyCode hr p).cuts).length = p.val.val.length := by
      simp [allDeltas,emptyCode,displacements]
    apply (end_motion a.label (virtualPath T p) rfl (empty_height hr T p)
      ((empty_mem hr T p _).mpr (.inl rfl))).trans
    rw [d,l]
    simpa only [e,zero_add,show virtualPath T p 0 = 0 from rfl,Int.cast_zero,zero_div,
      sub_zero,abs_zero] using g
  · rw [show a = emptyAssign hr T p from rfl,empty_log]
    have bad := empty_bad hp s (N := N) (L := L) p.property.1
    have g := run_gain hn ht hs hu hp hl le_rfl (z := padData (observed s)) p.val.property bad _ place
    simpa only [totalActive,emptyCode,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,CutRun.crossings,emptyRun,emptyScores,emptyBase] using g

#print axioms empty_geometry
end
end LongRunVariance.Symbol.Propagation
