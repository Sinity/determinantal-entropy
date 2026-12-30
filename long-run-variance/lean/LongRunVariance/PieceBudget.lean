import LongRunVariance.SideBound
import LongRunVariance.Round

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
open scoped Classical
variable {N L T τ : ℝ} {n : ℕ}

def pieceScore (N L : ℝ) (z : ℕ → Option ℝ) (p : Piece) :=
  running (fun i => scoreAtLevel N L z p.level (p.start+i)) p.len

def pieceLog (N L : ℝ) (z : ℕ → Option ℝ) (p : Piece) (h : ℝ) :=
  ∑ i : Fin p.len, siteLog N L h (z (p.start+i.val))

lemma piece_log_gain (hn : 0 ≤ N) (L : ℝ) (z : ℕ → Option ℝ) (p : Piece) (ε : ℝ) :
    ε * pieceScore N L z p - p.len*(N*ε^2/(2*L^2)) ≤
      pieceLog N L z p ((p.level:ℝ)/2+ε) - SideClass.logAt N L z p := by
  rw [pieceLog,SideClass.logAt,← sum_sub_distrib,pieceScore,running,← Fin.sum_univ_eq_sum_range,
    Finset.mul_sum]
  have e : (p.len:ℝ)*(N*ε^2/(2*L^2)) = ∑ _ : Fin p.len, N*ε^2/(2*L^2) := by simp
  rw [e,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  unfold scoreAtLevel
  cases z (p.start+i.val) with
  | none =>
    simp only [siteScore,siteLog,mul_zero,sub_self]
    have a : 0 ≤ N*ε^2/(2*L^2) := by positivity
    linarith
  | some d =>
    simp only [siteScore,siteLog]
    linarith [(edge_taylor (L := L) hn d ((p.level:ℝ)/2) ε).1]

lemma piece_curvature (hn : 0 ≤ N) (ht : 1 ≤ T) (hl : L^2 = (n+1:ℝ)*T^2)
    {m : ℕ} (hm : m ≤ n+1) {ε : ℝ} (he : |ε| ≤ T+1) :
    m*(N*ε^2/(2*L^2)) ≤ 2*N := by
  have t : 0 < T := by linarith
  have a : (m:ℝ) ≤ n+1 := by exact_mod_cast hm
  have b : ε^2 ≤ (2*T)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
  rw [hl,← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (n+1:ℝ)*(N*(2*T)^2) := by gcongr
    _ = _ := by ring

#print axioms piece_log_gain
#print axioms piece_curvature
end
end LongRunVariance.Symbol.Propagation
