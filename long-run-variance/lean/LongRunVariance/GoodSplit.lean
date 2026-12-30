import LongRunVariance.PointSplit

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n} {s : Fin (n+1) → ℤ}
variable {R N L T : ℝ} {A : ℤ → ℝ}

lemma free_split (ht : 1 ≤ T) (h : (jumps J).Nonempty) (sa : ∀ i, A (-i-1) = A i)
    (η : ℝ) (r : Levels J) (g : GoodLevels R N L s r) (f : Free J) :
    recordPoint η T N L A s ⟨⟨J,h⟩,r⟩ f = comparison η T N L s ⟨⟨J,h⟩,r⟩ *
      ∏ j : JumpSlot J, (recordJump s r g j).term A T (readSlots h f j) := by
  let v := (recordEquiv J s h).symm (r,f)
  have e : (record J v,readFree J v) = (r,f) := (recordEquiv J s h).apply_symm_apply _
  have p := congrArg Prod.fst e
  have q := congrArg Prod.snd e
  change record J v = r at p
  change readFree J v = f at q
  have u : ∀ r' : Levels J, record J v = r' → ∀ g' : GoodLevels R N L s r',
      expanded η A (broad T) (rawEdge N L) s J v = comparison η T N L s ⟨⟨J,h⟩,r'⟩ *
        ∏ j : JumpSlot J, (recordJump s r' g' j).term A T (readSlots h f j) := by
    rintro _ rfl g'
    rw [← q]
    exact point_split ht h sa η v g'
  exact u r p g

theorem good_split (ht : 1 ≤ T) (h : (jumps J).Nonempty) (sa : ∀ i, A (-i-1) = A i)
    (η : ℝ) (r : Levels J) (g : GoodLevels R N L s r) :
    SplitRecord R η T N L A s ⟨⟨J,h⟩,r⟩ := by
  let e := ((jumps J).orderIsoOfFin rfl).toEquiv
  let u := (Equiv.piCongrLeft StepPair e).trans (readSlots h).symm
  refine ⟨_,fun i => recordJump s r g (e i),u,?_,?_⟩
  · exact (e.sum_comp (fun j => (frontSlots J j.val).card+(backSlots J j.val).card)).le.trans
      (slot_count h)
  intro x
  refine (free_split ht h sa η r g (u x)).trans ?_
  refine congrArg (comparison η T N L s ⟨⟨J,h⟩,r⟩ * ·) ?_
  rw [← e.prod_comp (fun j => (recordJump s r g j).term A T (readSlots h (u x) j))]
  have p : (fun i => readSlots h (u x) (e i)) = x := u.symm_apply_apply x
  exact prod_congr rfl fun i _ => congrArg ((recordJump s r g (e i)).term A T) (congrFun p i)

#print axioms good_split
end
end LongRunVariance.Symbol.Propagation
