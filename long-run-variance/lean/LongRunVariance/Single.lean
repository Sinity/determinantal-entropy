import LongRunVariance.Gain

noncomputable section
namespace LongRunVariance.Symbol
open Real Finset

/-- Ratio of the edge likelihoods when the only broad jump is at i.
There are n interior edges and n+1 possible positions. -/
def suffixLog {n : ℕ} (N L : ℝ) (z : Fin n → ℝ) (s : ℝ) (i : Fin (n+1)) :=
  ∑ j ∈ univ.filter (fun j : Fin n => i ≤ j.castSucc),
    (logEdge N L (z j) s - logEdge N L (z j) 0)

def suffixScore {n : ℕ} (N L : ℝ) (z : Fin n → ℝ) (i : Fin (n+1)) :=
  ∑ j ∈ univ.filter (fun j : Fin n => i ≤ j.castSucc), edgeScore N L (z j) 0

lemma last_suffix {n : ℕ} (N L : ℝ) (z : Fin n → ℝ) (s : ℝ) :
    suffixLog N L z s (Fin.last n) = 0 := by
  apply sum_eq_zero
  intro j hj
  exact ((Fin.castSucc_lt_last j).not_ge (mem_filter.mp hj).2).elim

lemma suffix_bound {n : ℕ} {N L τ : ℝ} (hn : 0 ≤ N) (z : Fin n → ℝ)
    (s : ℝ) (i : Fin (n+1)) (h : |suffixScore N L z i| ≤ 2*τ) :
    -(2*τ*|s|) - (n+1:ℝ)*N*s^2/(2*L^2) ≤ suffixLog N L z s i := by
  let S := univ.filter (fun j : Fin n => i ≤ j.castSucc)
  have size : (S.card:ℝ) ≤ (n+1:ℝ) := by
    have le := card_le_univ S
    rw [Fintype.card_fin] at le
    exact_mod_cast le.trans (Nat.le_succ n)
  have sl : -(2*τ*|s|) ≤ suffixScore N L z i * s :=
    (abs_le.mp (show |suffixScore N L z i * s| ≤ 2*τ*|s| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _))).1
  have g : (S.card:ℝ)*(N*s^2/(2*L^2)) ≤ (n+1:ℝ)*N*s^2/(2*L^2) := by
    exact (mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ N*s^2/(2*L^2))).trans_eq (by ring)
  apply (sub_le_sub sl g).trans
  unfold suffixScore suffixLog
  rw [sum_mul,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  have q := (edge_taylor (L := L) hn (z j) 0 s).1
  rw [zero_add] at q
  linarith

lemma singleton_near {n : ℕ} {N L τ T M η c : ℝ} (hn : 0 ≤ N) (hm : 0 ≤ M)
    (hc : 0 ≤ c) (ht : 0 < T) (he : 0 ≤ η) (s : ℝ) (z : Fin n → ℝ)
    (good : ∀ i, |suffixScore N L z i| ≤ 2*τ) (W : Fin (n+1) → ℝ)
    (h : ∀ i, M*η*(c/T*exp (-|s|/T))*exp (suffixLog N L z s i) ≤ W i) :
    M*((n+1:ℝ)*η/T)*c*exp (-|s|/T - 2*τ*|s| - (n+1:ℝ)*N*s^2/(2*L^2)) ≤ ∑ i, W i := by
  let v := -(2*τ*|s|) - (n+1:ℝ)*N*s^2/(2*L^2)
  calc
    _ = ∑ _i : Fin (n+1), M*η*(c/T*exp (-|s|/T))*exp v := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      rw [show -|s|/T - 2*τ*|s| - (n+1:ℝ)*N*s^2/(2*L^2) = -|s|/T+v by unfold v; ring,exp_add]
      ring
    _ ≤ _ := sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (suffix_bound hn z s i (good i)))
        (by positivity)).trans (h i)

#print axioms singleton_near
end LongRunVariance.Symbol
