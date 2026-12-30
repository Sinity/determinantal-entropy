import LongRunVariance.Convolution
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace LongRunVariance.Symbol.Propagation
noncomputable section

lemma convolve_sum {a b : ℤ → ℂ} (ha : Summable a) (hb : Summable b) :
    Summable (convolve a b) := by
  let e (x : ℤ × ℤ) := (x.2,x.1-x.2)
  have he : Function.Injective e := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simp [e] at h
    obtain ⟨rfl,g⟩ := h
    simp_all
  exact ((summable_mul_of_summable_norm ha.norm hb.norm).comp_injective he).prod

structure Layer where
  kernel : ℤ → ℂ
  diagonal : ℤ → ℂ
  finite : Summable kernel
  contract : ∀ i, ‖diagonal i‖ ≤ 1

def Layer.step (l : Layer) (v : ℤ → ℂ) (j : ℤ) := l.diagonal j * convolve l.kernel v j

lemma Layer.step_le (l : Layer) (v : ℤ → ℂ) (j : ℤ) :
    ‖l.step v j‖ ≤ ‖convolve l.kernel v j‖ := by
  rw [Layer.step,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (l.contract j)

lemma Layer.step_sum (l : Layer) {v : ℤ → ℂ} (hv : Summable v) : Summable (l.step v) :=
  Summable.of_norm_bounded (convolve_sum l.finite hv).norm (l.step_le v)

lemma Layer.bound (l : Layer) {v : ℤ → ℂ} (hv : Summable v) {C : ℝ}
    (h : ∀ t, ‖series l.kernel t‖ ≤ C) : energy (l.step v) ≤ C^2 * energy v := by
  apply le_trans _ (convolve_energy l.finite hv h)
  exact (series_energy (l.step_sum hv)).summable.tsum_le_tsum
    (fun j => pow_le_pow_left₀ (norm_nonneg _) (l.step_le v j) _)
    (series_energy (convolve_sum l.finite hv)).summable

def propagate (v : ℤ → ℂ) : List Layer → ℤ → ℂ
  | [] => v
  | l :: ls => propagate (l.step v) ls

theorem propagated {C : ℝ} (ls : List Layer) (h : ∀ l ∈ ls, ∀ t, ‖series l.kernel t‖ ≤ C)
    {v : ℤ → ℂ} (hv : Summable v) :
    Summable (propagate v ls) ∧ energy (propagate v ls) ≤ (C^2)^ls.length * energy v := by
  induction ls generalizing v with
  | nil => simpa [propagate] using hv
  | cons l ls ih =>
    obtain ⟨s,g⟩ := ih (fun i hi => h i (by simp [hi])) (l.step_sum hv)
    refine ⟨s,g.trans ?_⟩
    rw [List.length_cons,pow_succ (C^2) ls.length,mul_assoc]
    exact mul_le_mul_of_nonneg_left (l.bound hv (h l (by simp))) (by positivity)

def pointMass (i j : ℤ) : ℂ := if j = i then 1 else 0

theorem entry_bound {C : ℝ} (hc : 0 ≤ C) (ls : List Layer)
    (h : ∀ l ∈ ls, ∀ t, ‖series l.kernel t‖ ≤ C) (i j : ℤ) :
    ‖propagate (pointMass i) ls j‖ ≤ C^ls.length := by
  have v : Summable (pointMass i) := (hasSum_ite_eq _ _).summable
  have e : energy (pointMass i) = 1 := by simp [energy,pointMass,apply_ite]
  obtain ⟨s,g⟩ := propagated ls h v
  have b := (series_energy s).summable.le_tsum j (fun _ _ => sq_nonneg _)
  rw [e,mul_one,← pow_mul,mul_comm, pow_mul] at g
  exact le_of_sq_le_sq (b.trans g) (by positivity)

#print axioms entry_bound
end
end LongRunVariance.Symbol.Propagation
