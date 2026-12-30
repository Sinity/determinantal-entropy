import LongRunVariance.Neighbors
import LongRunVariance.Price

namespace LongRunVariance.Symbol
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n}

def singleCode (i : Fin (n+1)) : ChargeCode (n+1) :=
  ⟨0,fun _ => i.castSucc,fun _ => Sum.inl ()⟩

lemma single_cost (i : Fin (n+1)) :
    cost (n+1) (100*log ((n+1:ℕ):ℝ)) ((((n+1:ℕ):ℝ)^800)⁻¹) (singleCode i) =
      exp (-800*log (n+1:ℝ)) := by
  rw [cost_exp (by positivity)]
  simp [distanceCode,distanceSlot,singleCode]

lemma Gap.recover (g : Gap J) (r : Levels J) (z : ℤ) :
    recoverSource (g.image r z) (singleCode g.newSlot) = ⟨J,r⟩ := by
  have p := insert_preserves (⟨J,r⟩ : Source n) {g.newSlot} (singleton_nonempty _) (fun _ => z)
  refine recover_exact _ _ _ _ p.1 ?_ p.2
  intro i
  have e : markers (singleCode g.newSlot).2.1 i ↔ i = g.newSlot := by
    simp [markers,singleCode,eq_comm]
  rw [e]
  have f : J g.newSlot = false := by simpa [jumps] using g.free
  constructor
  · rintro rfl
    exact ⟨(mem_filter.mp ((g.mem r z _).mpr (Or.inr rfl))).2,f⟩
  · rintro ⟨a,b⟩
    exact ((g.mem r z _).mp (mem_filter.mpr ⟨mem_univ _,a⟩)).resolve_left (by simp [jumps,b])

def forgetLevel (y : Label n) : Source n := ⟨y.1.val,y.2⟩

lemma forget_inj : Function.Injective (forgetLevel (n := n)) := by
  rintro ⟨⟨j,h⟩,a⟩ ⟨⟨k,p⟩,b⟩ e
  change (⟨j,a⟩ : Source n) = ⟨k,b⟩ at e
  cases e
  rfl

theorem single_charge {S : Set (Label n)} (W : Label n → ℝ)
    (find : ∀ y : S, ∃ (g : Gap y.val.1.val) (z : ℤ),
      |W y.val| ≤ W (g.image y.val.2 z)*exp (-800*log (n+1:ℝ))) :
    Charged (n+1) W (fun y : S => W y.val) := by
  choose g z b using find
  let image (y : S) := (g y).image y.val.2 (z y)
  let code (y : S) := singleCode (g y).newSlot
  refine ⟨fun y => (image y,code y),?_,?_⟩
  · exact recovery_injective (fun y : S => forgetLevel y.val) image code
      (fun y => (g y).recover y.val.2 (z y))
      (fun _ _ e _ _ => Subtype.ext (forget_inj e))
  · intro y
    simpa only [image,code,single_cost] using b y

#print axioms single_charge
end
end LongRunVariance.Symbol
