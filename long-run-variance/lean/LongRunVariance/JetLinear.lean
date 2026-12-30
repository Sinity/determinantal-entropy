import LongRunVariance.WeightedJet

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset

namespace JetCap
variable {m : ℕ} {x r A B : ℝ} {f g : ℝ → ℂ}

lemma sub (h : JetCap m x r A f) (k : JetCap m x r B g) (p : 0 ≤ r) :
    JetCap m x r (A+B) (f-g) := by
  refine ⟨h.smooth.sub k.smooth,add_nonneg h.nonneg k.nonneg,?_⟩
  intro i hi
  rw [iteratedDeriv_sub (h.lower hi).smooth.contDiffAt (k.lower hi).smooth.contDiffAt]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg p i)).trans
  rw [mul_add]
  exact add_le_add (h.bound i hi) (k.bound i hi)

lemma constant (c : ℂ) (h : ‖c‖ ≤ A) : JetCap m x r A (fun _ => c) := by
  have a := (norm_nonneg _).trans h
  refine ⟨contDiff_const,a,?_⟩
  intro i _
  cases i with
  | zero => simpa
  | succ i => simpa [iteratedDeriv_const] using a

def average {n : ℕ} (u : Fin n → ℝ → ℂ) (y : ℝ) :=
  (n:ℂ)⁻¹ * ∑ i, u i y

lemma mean {n : ℕ} (hn : 0 < (n:ℝ)) {u : Fin n → ℝ → ℂ}
    (h : ∀ i, JetCap m x r A (u i)) (p : 0 ≤ r) (a : 0 ≤ A) :
    JetCap m x r A (average u) := by
  have g : ContDiff ℝ m (fun y => ∑ i, u i y) := ContDiff.sum fun i _ => (h i).smooth
  refine ⟨contDiff_const.mul g,a,?_⟩
  intro j hj
  unfold average
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sum (fun i _ => ((h i).lower hj).smooth.contDiffAt),
    norm_mul,norm_inv,Complex.norm_natCast,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg p _))
    (inv_nonneg.mpr hn.le)).trans
  rw [mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ => (h i).bound j hj))
    (inv_nonneg.mpr hn.le)).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hn.ne']

#print axioms mean
end JetCap
end
end LongRunVariance.Symbol.Propagation
