import LongRunVariance.Charge
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace LongRunVariance.Symbol
noncomputable section
open Real

def radius (i : ℤ) := |(i:ℝ)/2|
def decay (R : ℝ) (i : ℤ) := exp (-radius i/(8*R))

lemma decay_sum {R : ℝ} (hr : 1 ≤ R) :
    ∃ B ≤ 34*R, HasSum (decay R) B := by
  have hp : 0 < R := by linarith
  obtain ⟨B,hb,h⟩ := slot_bound (show 0 < 8*R/3 by positivity)
  have f : Function.Injective (Sum.inr : ℤ → Slot) := Sum.inr_injective
  have g : decay R = residual (8*R/3) ∘ Sum.inr := by
    funext i
    simp only [decay,radius,Function.comp_apply,residual,Sum.elim_inr,abs_div,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  rw [g]
  refine ⟨_,?_,(h.summable.comp_injective f).hasSum⟩
  apply (tsum_comp_le_tsum_of_inj h.summable (residual_pos _) f).trans
  rw [h.tsum_eq]
  linarith

lemma decay_pair_sum {R B : ℝ} (g : HasSum (decay R) B) (D : ℝ) :
    HasSum (fun p : ℤ × ℤ => D*(decay R p.1*decay R p.2)) (D*(B*B)) :=
  (g.mul g (summable_mul_of_summable_norm g.summable.norm g.summable.norm)).mul_left D

lemma complex_sum_bound {I : Type} {f : I → ℂ} {g : I → ℝ} {a : ℝ} (s : HasSum g a)
    (b : ∀ i, ‖f i‖ ≤ g i) : Summable f ∧ ‖∑' i, f i‖ ≤ a := by
  have t : Summable f := Summable.of_norm_bounded s.summable b
  exact ⟨t,(norm_tsum_le_tsum_norm t.norm).trans
    ((t.norm.tsum_le_tsum b s.summable).trans_eq s.tsum_eq)⟩

theorem pair_decay {R D : ℝ} (hr : 1 ≤ R) (hd : 0 ≤ D) {f : ℤ × ℤ → ℂ}
    (h : ∀ i j, ‖f (i,j)‖ ≤ D * (decay R i * decay R j)) :
    Summable f ∧ ‖∑' ij, f ij‖ ≤ D * (34*R)^2 := by
  obtain ⟨B,hb,g⟩ := decay_sum hr
  have bp : 0 ≤ B := by rw [← g.tsum_eq]; exact tsum_nonneg fun _ => (exp_pos _).le
  have a := decay_pair_sum g D
  have le : ∀ p : ℤ × ℤ, ‖f p‖ ≤ D*(decay R p.1*decay R p.2) := by
    rintro ⟨i,j⟩
    exact h i j
  obtain ⟨s,u⟩ := complex_sum_bound a le
  refine ⟨s,u.trans ?_⟩
  rw [← sq B]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp hb 2) hd

#print axioms pair_decay
end
end LongRunVariance.Symbol
