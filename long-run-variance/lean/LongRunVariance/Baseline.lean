import LongRunVariance.Plateau
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace LongRunVariance.Symbol
open Finset
variable {n : ℕ}

def baseline (η : ℝ) (b p : ℤ → ℝ) (s : Fin (n+1) → ℤ) (y : Label n) :=
  (∏ i, component η (fun _ => 1) b (y.1.val i) (rise y.1.val s y.2 i)) *
    ∏ j : Fin n, p (doubled (s j.castSucc) j.castSucc - plateau y.1.val s y.2 j.castSucc)

lemma baseline_pos {η : ℝ} {b p : ℤ → ℝ} (he : 0 < η) (hu : η < 1)
    (hb : ∀ i, 0 < b i) (hp : ∀ i, 0 < p i) (s : Fin (n+1) → ℤ) (y : Label n) :
    0 < baseline η b p s y := by
  refine mul_pos (prod_pos fun i _ => ?_) (prod_pos fun _ _ => hp _)
  unfold component
  split
  · exact mul_pos he (hb _)
  · exact mul_pos (sub_pos.mpr hu) zero_lt_one

theorem baseline_sum {η : ℝ} {b p : ℤ → ℝ} (he : 0 < η) (hu : η < 1)
    (hb : ∀ i, 0 < b i) (hp : ∀ i, 0 < p i) (h : Summable b) (le : ∀ i, p i ≤ 1)
    (s : Fin (n+1) → ℤ) : Summable (baseline η b p s) := by
  classical
  apply (summable_sigma_of_nonneg fun y => (baseline_pos he hu hb hp s y).le).mpr
  refine ⟨?_,(hasSum_fintype _).summable⟩
  rintro ⟨J,hJ⟩
  let δ : ℤ → ℝ := fun i => if i = 0 then 1 else 0
  have hd : Summable δ := by simpa [δ] using (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable
  have hs (i) : Summable (component η δ b (J i)) := by
    cases J i
    · exact hd.mul_left _
    · exact h.mul_left _
  have g := tensor_real (fun i => component η δ b (J i)) hs
  refine Summable.of_nonneg_of_le (fun r => (baseline_pos he hu hb hp s ⟨⟨J,hJ⟩,r⟩).le)
    ?_ (g.comp_injective (rise_injective J s))
  intro r
  let v := rise J s r
  have e (i) : component η (fun _ => 1) b (J i) (v i) = component η δ b (J i) (v i) := by
    by_cases hj : J i = true
    · simp [component,hj]
    · have eq : v i = 0 := rise_free J s r (by simp [jumps,hj])
      simp [component,hj,δ,eq]
  unfold baseline
  dsimp only [Function.comp_apply]
  refine le_trans (mul_le_of_le_one_right ?_ ?_) ?_
  · apply prod_nonneg
    intro i _
    unfold component
    split
    · exact (mul_pos he (hb _)).le
    · exact (mul_pos (sub_pos.mpr hu) zero_lt_one).le
  · exact prod_le_one₀ (fun _ _ => (hp _).le) (fun _ _ => le _)
  · exact le_of_eq (prod_congr rfl fun i _ => e i)

#print axioms baseline_sum
end LongRunVariance.Symbol
