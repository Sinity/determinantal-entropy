import LongRunVariance.LossSum

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
open scoped Classical
variable {n : ℕ} {R N L T C η : ℝ} {A : ℤ → ℝ}

theorem bad_of_charge (hr : 0 < R) (hn : 0 ≤ N) (hl : 0 < L) (le : N/L ≤ 1/(100*R))
    (hc : 0 ≤ C) (ha : Summable A) (strip : Strip (onOdd A) R C) (ht : 1 ≤ T)
    (sa : ∀ i, A (-i-1) = A i) (he : 0 < η) (hu : η < 1) (t : 2 ≤ n+1)
    (s : Fin (n+1) → ℤ)
    (charge : Charged (n+1) (comparison η T N L s) (lossValue hr hn hl le strip ht η s)) :
    BadActual A η R T N L s := by
  let f := lossValue hr hn hl le strip ht η s
  let g := groupValue hr hn hl le strip ht η s
  let E := emptyWeight η A (broad T) (rawEdge N L) s
  obtain ⟨_,hw,_,pos,_⟩ := comparison_sum he hu ht hn L s
  have sm : Summable f := loss_summable t hw (fun i => (pos i).le) charge
  have sg : Summable g := sm.comp_injective Sum.inl_injective
  have split := Summable.tsum_sum (f := f) (sm.comp_injective Sum.inl_injective)
    (sm.comp_injective Sum.inr_injective)
  have grouped : (∑' i, g i) = ∑' i : Failed R N L s,
      actualWeight η A (broad T) (rawEdge N L) s i.val := by
    rw [sg.tsum_sigma]
    exact tsum_congr fun i => (record_partition hr hn hl le hc ha strip ht sa η
      i.val.1.property s i.val.2).tsum_eq
  refine ⟨_,f,if EmptyGood R N L s then E else 0,?_,charge,?_⟩
  · change _ + E = _ + ∑' i, f i
    rw [split]
    change _ + E = _ + ((∑' i, g i) + ∑' p, emptyValue hr hn hl le A η s p)
    rw [grouped,← add_assoc,add_comm (if EmptyGood R N L s then E else 0),add_assoc]
    exact congrArg (_ + ·) (empty_total hr hn hl le hc ha strip η s (broad T))
  · by_cases a : EmptyGood R N L s
    · exact Or.inr ⟨if_pos a,a⟩
    · exact Or.inl (if_neg a)

#print axioms bad_of_charge
end
end LongRunVariance.Symbol.Propagation
