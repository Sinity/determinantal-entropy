import LongRunVariance.GapChange
import LongRunVariance.GroupPrice
import LongRunVariance.Round
import LongRunVariance.Likelihood

namespace LongRunVariance.Symbol
noncomputable section
open Real Finset
variable {n : ℕ} {J : Mask n}

def Gap.base (g : Gap J) (r : Levels J) (s : Fin (n+1) → ℤ) := (plateau J s r g.a:ℝ)/2

def Gap.score (g : Gap J) (r : Levels J) (s : Fin (n+1) → ℤ) (N L : ℝ) :=
  ∑ i ∈ Ico g.a g.b, edgeScore N L (Propagation.datum s i) (g.base r s)

lemma Gap.likelihood_difference (g : Gap J) (h : (jumps J).Nonempty) (r : Levels J)
    (s : Fin (n+1) → ℤ) (N L : ℝ) (z : ℤ) :
    likelihood N L s (g.image r z) - likelihood N L s ⟨⟨J,h⟩,r⟩ =
      ∑ i ∈ Ico g.a g.b, (logEdge N L (Propagation.datum s i) ((doubled z g.a:ℝ)/2) -
        logEdge N L (Propagation.datum s i) (g.base r s)) := by
  have e : Ico g.a g.b = univ.filter (fun i => g.a ≤ i ∧ i < g.b) := by ext; simp
  rw [likelihood,likelihood,← sum_sub_distrib,e,sum_filter,Fin.sum_univ_castSucc]
  rw [if_neg (show ¬ (g.a ≤ Fin.last n ∧ Fin.last n < g.b) from
    fun p => p.2.not_ge (Fin.le_last _)),add_zero]
  apply sum_congr rfl
  intro i _
  split
  · rename_i p
    obtain ⟨u,v⟩ := g.inside r z s _ p.1 p.2
    simp only [u,v,base,Propagation.datum,observed]
  · rename_i p
    rw [g.outside r z s i.castSucc (by omega)]
    exact sub_self _

theorem Gap.gain_lower (g : Gap J) (h : (jumps J).Nonempty) (r : Levels J)
    (s : Fin (n+1) → ℤ) {N : ℝ} (hn : 0 ≤ N) (L : ℝ) (z : ℤ) :
    let ε := (doubled z g.a:ℝ)/2 - g.base r s
    ε*g.score r s N L - (n+1:ℝ)*N*ε^2/(2*L^2) ≤
      likelihood N L s (g.image r z) - likelihood N L s ⟨⟨J,h⟩,r⟩ := by
  intro ε
  rw [g.likelihood_difference]
  let S := Ico g.a g.b
  have p : (S.card:ℝ) ≤ (n+1:ℝ) := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin _)
  have e : (doubled z g.a:ℝ)/2 = g.base r s+ε := by unfold ε; ring
  apply le_trans (b := ∑ i ∈ S, (edgeScore N L (Propagation.datum s i) (g.base r s)*ε -
    N*ε^2/(2*L^2)))
  · rw [sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul,score,mul_comm ε]
    apply sub_le_sub_left
    rw [show (S.card:ℝ)*(N*ε^2/(2*L^2)) = S.card*N*ε^2/(2*L^2) by ring]
    gcongr
  · apply sum_le_sum
    intro i _
    rw [e]
    linarith [(edge_taylor (L := L) hn (Propagation.datum s i) (g.base r s) ε).1]

#print axioms Gap.gain_lower
end
end LongRunVariance.Symbol
