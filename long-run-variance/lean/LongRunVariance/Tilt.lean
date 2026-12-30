import LongRunVariance.Curvature
import LongRunVariance.Prefix

noncomputable section
namespace LongRunVariance.Symbol
open Real Finset

def logEdge (N L z h : ℝ) := -N * potential ((z-h)/L)
def edgeScore (N L z h : ℝ) := N/L * score ((z-h)/L)
def residualEdge (N L z h u : ℝ) :=
  exp (logEdge N L z (h+u) - logEdge N L z h - edgeScore N L z h*u)

lemma edge_deriv (N L z h : ℝ) :
    HasDerivAt (logEdge N L z) (edgeScore N L z h) h := by
  have g : HasDerivAt (fun x => (z-x)/L) ((0-1)/L) h :=
    ((hasDerivAt_const _ _).sub (hasDerivAt_id' h)).div_const _
  convert ((potential_deriv _).comp h g).const_mul (-N) using 1 <;> try rfl
  unfold edgeScore
  ring

lemma edge_taylor {N L : ℝ} (hn : 0 ≤ N) (z h u : ℝ) :
    -(N*u^2/(2*L^2)) ≤ logEdge N L z (h+u) - logEdge N L z h - edgeScore N L z h*u ∧
    logEdge N L z (h+u) - logEdge N L z h - edgeScore N L z h*u ≤ 0 := by
  obtain ⟨a,b⟩ := quadratic_bound ((z-h)/L) ((z-(h+u))/L)
  rw [show (z-(h+u))/L-(z-h)/L = -(u/L) by ring,neg_sq] at b
  rw [show (z-(h+u))/L-(z-h)/L = -(u/L) by ring] at a
  unfold logEdge edgeScore
  constructor
  · have g := mul_le_mul_of_nonneg_left b hn
    rw [div_pow] at g
    simp only [div_eq_mul_inv,← inv_pow,mul_inv_rev] at g ⊢
    linarith
  · have g := mul_nonneg hn a
    simp only [div_eq_mul_inv] at g ⊢
    linarith

lemma residual_bounds {N L : ℝ} (hn : 0 ≤ N) (z h u : ℝ) :
    0 < residualEdge N L z h u ∧ residualEdge N L z h u ≤ 1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (edge_taylor hn z h u).2⟩

variable {m : ℕ}
def tilt (a : Fin m → ℝ) (i : Fin m) := ∑ j ∈ Ici i, a j

lemma tilt_identity (a r : Fin m → ℝ) :
    ∑ j, a j * partialSums r j = ∑ i, tilt a i * r i := by
  simp only [partialSums,tilt,mul_sum,sum_mul]
  simp_rw [show ∀ j : Fin m, Iic j = univ.filter (· ≤ j) by intro j; ext; simp,
    show ∀ i : Fin m, Ici i = univ.filter (i ≤ ·) by intro i; ext; simp,sum_filter]
  rw [sum_comm]

lemma tilt_bound (a : Fin m → ℝ) {τ : ℝ} (ht : 0 ≤ τ)
    (h : ∀ i, |partialSums a i| ≤ 2*τ) (i : Fin m) : |tilt a i| ≤ 4*τ := by
  have g : |∑ j ∈ Iio i, a j| ≤ 2*τ := by
    by_cases q : i.val = 0
    · have e : Iio i = ∅ := by ext j; simp [Fin.lt_def,q]
      rw [e,sum_empty,abs_zero]; positivity
    · let k : Fin m := ⟨i.val-1,by omega⟩
      have e : Iio i = Iic k := by ext j; rw [mem_Iio,mem_Iic,Fin.lt_def,Fin.le_def]; dsimp only [k]; omega
      rw [e]; exact h k
  have hi := i.isLt
  let l : Fin m := ⟨m-1,by omega⟩
  have eq : partialSums a l = (∑ j ∈ Iio i, a j) + tilt a i := by
    have e : Iic l = univ := by ext j; rw [mem_Iic,Fin.le_def]; simp only [mem_univ,iff_true,l]; omega
    rw [partialSums,e,tilt,← sum_union (disjoint_left.mpr fun j x y =>
      (mem_Iio.mp x).not_ge (mem_Ici.mp y))]
    congr 1
    ext j; simp [lt_or_ge]
  have v := h l
  rw [eq] at v
  exact abs_le.mpr ⟨by linarith [(abs_le.mp v).1,(abs_le.mp g).2],
    by linarith [(abs_le.mp v).2,(abs_le.mp g).1]⟩

#print axioms edge_taylor
#print axioms tilt_identity
#print axioms tilt_bound
end LongRunVariance.Symbol
