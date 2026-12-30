import LongRunVariance.Insertions
import LongRunVariance.JumpPrice

namespace LongRunVariance.Symbol
noncomputable section
open Real Finset
variable {n : ℕ}

def broadProduct (η T : ℝ) (J : Mask n) (v : Fin (n+1) → ℤ) :=
  ∏ i, component η (fun _ => 1) (halfBroad T) (J i) (v i)

def changeLength (x : Source n) (y : Label n) (v w : Fin (n+1) → ℤ) (i : Fin (n+1)) :=
  if x.1 i then halfDistance (v i-w i) else if y.1.val i then halfDistance (w i) else 0

lemma component_positive {η T : ℝ} (he : 0 < η) (hu : η < 1) (ht : 1 ≤ T) (a : Bool) (v : ℤ) :
    0 < component η (fun _ => 1) (halfBroad T) a v := by
  cases a
  · exact mul_pos (sub_pos.mpr hu) zero_lt_one
  · exact mul_pos he (halfBroad_pos ht v)

theorem compare_jumps {η T : ℝ} (he : 0 < η) (hu : η < 1) (ht : 1 ≤ T)
    (x : Source n) (y : Label n) (h : Preserves x y) (v w : Fin (n+1) → ℤ) :
    broadProduct η T x.1 v ≤ broadProduct η T y.1.val w *
      exp ((inserted x y).card * log (T/(η*smallC)) +
        (∑ i, changeLength x y v w i)/T) := by
  let B := log (T/(η*smallC))
  let costAt (i) := (if i ∈ inserted x y then B else 0) + changeLength x y v w i / T
  have e : (∑ i, costAt i) = (inserted x y).card*B + (∑ i, changeLength x y v w i)/T := by
    unfold costAt
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
      nsmul_eq_mul,← sum_div]
  rw [← e,exp_sum,broadProduct,broadProduct,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => (component_positive he hu ht _ _).le) fun i _ => ?_
  have mem : i ∈ inserted x y ↔ y.1.val i = true ∧ x.1 i = false := by
    simpa using mem_inserted x y i
  cases hx : x.1 i with
  | true =>
    have hy := h.1 i hx
    simp [component,costAt,mem,hx,hy,changeLength,mul_assoc]
    exact mul_le_mul_of_nonneg_left (old_jump ht _ _) he.le
  | false =>
    cases hy : y.1.val i with
    | false => simp [component,costAt,mem,hx,hy,changeLength]
    | true => simpa [component,costAt,mem,hx,hy,changeLength,B] using new_jump ht he (w i)

#print axioms compare_jumps
end
end LongRunVariance.Symbol
