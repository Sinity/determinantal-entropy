import LongRunVariance.EvenPath
import LongRunVariance.EdgeLaw

noncomputable section
namespace LongRunVariance.Symbol
open Real

lemma clip_height {L N : ℝ} (hl : 1 ≤ L) (hn : 1 ≤ N) :
    ∃ B : ℝ, 0 < B ∧ (∃ k : ℤ, B = k + 1/2) ∧ B^2 ≤ 484*L^2 ∧ 9*N ≤ N/(2*L)*B := by
  let k := ⌈20*L⌉
  have lb : 20*L ≤ (k:ℝ) := Int.le_ceil _
  have ub : (k:ℝ) < 20*L+1 := Int.ceil_lt_add_one _
  have hp : 0 < L := by linarith
  have h : 0 < (k:ℝ)+1/2 := by linarith
  refine ⟨_,h,⟨k,rfl⟩,?_,?_⟩
  · have g := pow_le_pow_left₀ h.le (show (k:ℝ)+1/2 ≤ 22*L by linarith) 2
    nlinarith
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith

lemma exp_cost {a b t : ℝ} (ht : 0 < t) (h : 1 ≤ log t)
    (ha : a ≤ t/9) (hb : 0 ≤ b) (he : b ≤ 3*(2:ℝ)^log t) : a*b*b ≤ t^3 := by
  have le : (2:ℝ)^log t ≤ t := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    apply le_trans _ (Real.exp_log ht).le
    apply Real.exp_le_exp.mpr
    exact mul_le_of_le_one_left (by linarith) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  have g : b ≤ 3*t := by linarith
  calc
    _ ≤ t/9*(3*t)*(3*t) := by gcongr
    _ = _ := by ring

/-- After fixing the edge kernel only the signed input q and positivity
of the internal path remain. The constant c is its edge normalizer. -/
theorem of_cosh_edge {C : ℝ} {M : ℕ} (hc : 1 ≤ C)
    (h : ∀ n : ℕ, M ≤ n → 1 ≤ (n:ℝ) ∧ 1 ≤ log n ∧
      ∃ (m : ℕ) (q : ℤ → ℝ) (L v a : ℝ),
      1 ≤ L ∧ L^2 ≤ C*n*log n^4 ∧
      HasSum q 1 ∧ (∀ i, q (-i-1) = q i) ∧ HasSum (fun i => q i * step i ^ 2) v ∧
      v ≤ C/n ∧ ExpBound q step (log n/(2*L)) a ∧ a ≤ (n:ℝ)/9 ∧
      ∀ c : ℝ, 0 < c → ∀ s : Fin (m+1) → ℤ,
        0 ≤ pathMass q (fun i => c / cosh ((i:ℝ)/L) ^ log n) s) :
    MainStatement := by
  apply of_even_weights (C := 484*C) (N := M) (by linarith)
  intro n hn
  obtain ⟨nt,nl,m,q,L,v,a,hl,bl,hq,sq,mq,hv,ea,ha,hm⟩ := h n hn
  have lp : 0 < L := by linarith
  have np : 0 < (n:ℝ) := by linarith
  have ln : 0 < log n := by linarith
  obtain ⟨c,cp,hp⟩ := edge_normalizer lp nl
  obtain ⟨ep,sp,⟨u,hu,mu⟩,⟨b,hb,eb⟩⟩ := edge_estimates lp nl cp.le hp (fun _ => rfl)
  obtain ⟨B,hB,k,bB,rB⟩ := clip_height hl nl
  have nn : 0 ≤ b := by
    unfold ExpBound at eb
    rw [← eb.tsum_eq]
    exact tsum_nonneg fun _ => by positivity
  refine ⟨m,q,_,B,_,v,u,a,b,hq,hp,sq,sp,ep,mq,mu,hm c cp,hB,k,?_,by positivity,rB,
    ea,eb,exp_cost np nl ha nn hb,?_,?_⟩
  · linarith
  · exact hv.trans (div_le_div_of_nonneg_right (by linarith) np.le)
  · have g : u ≤ 24*(C*n*log n^3) := by
      apply hu.trans
      rw [div_le_iff₀ ln]
      linarith
    have d : C/(n:ℝ) ≤ C*n*log n^3 := by
      have cp' : 0 ≤ C := by linarith
      calc
        _ ≤ C := div_le_self cp' nt
        _ ≤ C*n := le_mul_of_one_le_right cp' nt
        _ ≤ _ := le_mul_of_one_le_right (mul_nonneg cp' np.le) (one_le_pow₀ nl)
    have c0 : 0 ≤ C := by linarith
    have w0 : 0 ≤ C*n*log n^3 := by positivity
    linarith

#print axioms of_cosh_edge
end LongRunVariance.Symbol
