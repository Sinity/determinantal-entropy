import LongRunVariance.Insertions

namespace LongRunVariance.Symbol
noncomputable section
open Real
variable {n : ℕ} {τ : ℝ} {select : Source n → List Run}

def groupTravel (x : CutGroup τ n select) :=
  ((allDeltas x.cuts).map fun d : ℤ => |(d:ℝ)|/2).sum

def priced (T : ℝ) (x : CutGroup τ n select) (y : Label n) (w v : ℝ) : Prop :=
  let t := ((allDeltas x.cuts).length:ℝ)
  let k := (totalActive x.cuts:ℝ)
  let q := ((inserted x.src y).card:ℝ)
  let U := groupTravel x
  let N := log (n+1:ℝ)
  let R := 100*N
  ∃ A B : ℝ, A ≤ N ∧ B ≤ 20*N ∧ |v| ≤ w *
    exp ((t+1)*A - 900*k*N + q*B + (U+2*t*(T+1))/T - U/(2*R))

theorem group_charge {X : Type} (ht : 0 < τ) (group : X → CutGroup τ n select)
    (inj : Function.Injective group) (image : X → Label n)
    (h : ∀ i, (inserted (group i).src (image i)).card ≤ (allDeltas (group i).cuts).length+1)
    (p : ∀ i, Preserves (group i).src (image i))
    {T : ℝ} (hn : 1 ≤ log (n+1:ℝ)) (ht1 : 1 ≤ T) (tr : 6*(100*log (n+1:ℝ)) ≤ T)
    (W : Label n → ℝ) (pos : ∀ i, 0 ≤ W i) (f : X → ℝ)
    (price : ∀ i, priced T (group i) (image i) (W (image i)) (f i)) :
    Charged (n+1) W f := by
  refine ⟨_,encoded_groups ht group inj image h p,?_⟩
  intro i
  let x := group i
  let y := image i
  let c := encodeGroup ht x y (h i)
  have length := cut_count ht x.cuts
  have g : 0 < x.cuts.length := List.length_pos_iff.mpr x.nonempty
  have one : 1 ≤ totalActive x.cuts := g.trans_le length.1
  have eq : c.pack.1+1 = totalActive x.cuts := Nat.sub_add_cancel one
  have ec : (c.pack.1:ℝ)+1 = (totalActive x.cuts:ℝ) := by exact_mod_cast eq
  have d : distanceCode c.pack = groupTravel x := c.distance
  obtain ⟨A,B,a,b,w⟩ := price i
  apply w.trans
  change _ ≤ W y * cost (n+1) _ _ c.pack
  rw [cost_exp (by positivity),ec,d,Nat.cast_add,Nat.cast_one]
  have u : 0 ≤ groupTravel x := d ▸ distance_nonneg c.pack
  have q : (inserted x.src y).card ≤ 3*totalActive x.cuts := by
    have le : (inserted x.src y).card ≤ (allDeltas x.cuts).length+1 := h i
    omega
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (log_price hn (by linarith) ht1 tr
    (by exact_mod_cast one) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast length.2) (by exact_mod_cast q) u a b)) (pos _)

#print axioms group_charge
end
end LongRunVariance.Symbol
