import LongRunVariance.DrawPair

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Set
variable {a : ℝ}

lemma draw_zero (ha : 0 < a) (d : ℝ) (f : Wave) (x : Torus)
    (h : ∀ u ∈ Icc 0 a, f (x+turn (d*u)) = 0) : draw ha d f x = 0 := by
  change (∫ u in (0:ℝ)..a, drawTerm d f x u) = 0
  have g : (∫ u in (0:ℝ)..a, drawTerm d f x u) = ∫ _ in (0:ℝ)..a, (0:ℂ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ha.le] at hu
    rw [drawTerm,h u hu,mul_zero]
  rw [g]
  simp

lemma pair_zero (ha : 0 < a) (f : Wave) (t : ℝ)
    (h : ∀ x : ℝ, |x-t| ≤ a → f (turn x) = 0) : drawPair ha f (turn t) = 0 := by
  rw [drawPair,ContinuousLinearMap.comp_apply]
  apply draw_zero
  intro u hu
  apply draw_zero
  intro v hv
  rw [← turn_add,← turn_add]
  apply h
  rw [abs_le]
  constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]

lemma repeat_zero (ha : 0 < a) (f : Wave) (m : ℕ) (t : ℝ)
    (h : ∀ x : ℝ, |x-t| ≤ m*a → f (turn x) = 0) :
    (drawPair ha ^ m) f (turn t) = 0 := by
  induction m generalizing t with
  | zero =>
    rw [pow_zero]
    exact h t (by simp)
  | succ m ih =>
    rw [pow_succ']
    change drawPair ha ((drawPair ha ^ m) f) (turn t) = 0
    apply pair_zero
    intro y hy
    apply ih
    intro x hx
    apply h
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le x y t).trans (add_le_add hx hy)

def drawArc (a : ℝ) := turn '' Icc (-(24*a)) (24*a)

lemma arc_closed (a : ℝ) : IsClosed (drawArc a) :=
  (isCompact_Icc.image turn_continuous).isClosed

theorem vanishes_off_arc (ha : 0 < a) (f : Wave) (h : ∀ y ∈ drawArc a, f y = 0) :
    (drawPair ha ^ 24) f 0 = 0 := by
  rw [show (0:Torus) = turn 0 by simp [turn]]
  apply repeat_zero
  intro x hx
  norm_num at hx
  exact h _ ⟨x,abs_le.mp hx,rfl⟩

#print axioms vanishes_off_arc
end
end LongRunVariance.Symbol.Propagation
