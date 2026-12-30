import LongRunVariance.StepTail
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace LongRunVariance.Symbol
open Real Finset

/-- An end marker or a displacement measured in half-integer units. -/
abbrev Slot := Unit ⊕ ℤ
def residual (R : ℝ) : Slot → ℝ :=
  Sum.elim (fun _ => 1) (fun i => exp (-|(i:ℝ)|/(6*R)))

lemma residual_pos (R : ℝ) (s : Slot) : 0 ≤ residual R s := by
  cases s
  · exact zero_le_one
  · exact (exp_pos _).le

lemma slot_bound {R : ℝ} (hr : 0 < R) :
    ∃ B ≤ 2+12*R, HasSum (residual R) B := by
  let q := exp (-(1/(6*R)))
  have l : q < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have g := hasSum_geometric_of_lt_one (show 0 ≤ q from (exp_pos _).le) l
  let f (i : ℤ) := exp (-|(i:ℝ)|/(6*R))
  have p : HasSum (fun n : ℕ => f n) (1-q)⁻¹ := by
    convert g using 1
    funext n
    simp only [f,q,Int.cast_natCast,Nat.abs_cast,← exp_nat_mul]
    congr 1
    ring
  have m : HasSum (fun n : ℕ => f (-n)) (1-q)⁻¹ := by
    simpa only [f,Int.cast_neg,abs_neg] using p
  have t := HasSum.of_nat_of_neg (f := f) p m
  have one : HasSum (fun _ : Unit => (1:ℝ)) 1 := by simpa using hasSum_fintype (fun _ : Unit => (1:ℝ))
  have h : HasSum (residual R) (1+((1-q)⁻¹+(1-q)⁻¹-f 0)) := HasSum.sum one t
  refine ⟨_,?_,h⟩
  have b := geometric_cost (show 0 < 3*R by positivity)
  rw [show 2*(3*R) = 6*R by ring] at b
  rw [show f 0 = 1 by simp [f]]
  unfold q
  linarith

abbrev Payload (n k : ℕ) := (Fin (3*k) → Fin (n+1)) × (Fin (2*k) → Slot)
abbrev ChargeCode (n : ℕ) := Σ j : ℕ, Payload n (j+1)

def cost (n : ℕ) (R δ : ℝ) (c : ChargeCode n) :=
  δ^(c.1+1) * ∏ i, residual R (c.2.2 i)

lemma cost_pos {n : ℕ} (R : ℝ) {δ : ℝ} (hd : 0 ≤ δ) (c : ChargeCode n) :
    0 ≤ cost n R δ c := mul_nonneg (pow_nonneg hd _) (prod_nonneg fun i _ => residual_pos _ _)

lemma level_sum (n j : ℕ) (δ : ℝ) {R B : ℝ} (h : HasSum (residual R) B) :
    HasSum (fun x : Payload n (j+1) => cost n R δ ⟨j,x⟩)
      ((δ * (n+1:ℝ)^3 * B^2)^(j+1)) := by
  have a := hasSum_fintype (fun _ : Fin (3*(j+1)) → Fin (n+1) => δ^(j+1))
  have b := tensor_sum (n := 2*(j+1)) (fun _ => residual R) (fun _ => B) (fun _ => h)
  convert cross_sum a b using 1 <;> try rfl
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,prod_const,mul_pow,← pow_mul]
  ring

#print axioms slot_bound
#print axioms level_sum
end LongRunVariance.Symbol
