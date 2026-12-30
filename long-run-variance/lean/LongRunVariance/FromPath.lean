import LongRunVariance.SiteBounds

noncomputable section
namespace LongRunVariance.Symbol
open MeasureTheory ProbabilityTheory Real Windows

/-- All remaining construction hypotheses concern one signed step law,
one edge law and the internal mass of one finite path. -/
def pathFamily (C : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → ∃ (S : Symbol) (m : ℕ) (q p : ℤ → ℝ) (B r v u a b : ℝ),
    Centered q step v ∧ Centered p (fun k : ℤ => (k:ℝ)) u ∧ (∀ i, 0 ≤ p i) ∧
    transforms q step S.q ∧ transforms p (fun k : ℤ => (k:ℝ)) S.p ∧
    (∀ s : Fin (m+1) → ℤ, 0 ≤ pathMass q p s) ∧
    0 < B ∧ (∃ k : ℤ, B = k + 1/2) ∧ B^2 ≤ C*n*log n^4 ∧
    0 ≤ r ∧ 9*log n ≤ r*B ∧ ExpBound q step r a ∧
    ExpBound p (fun k : ℤ => (k:ℝ)) r b ∧ a*b*b ≤ (n:ℝ)^3 ∧
    v ≤ C/n ∧ v+2*u ≤ C*n*log n^3

theorem main_of_path {C : ℝ} {N : ℕ} (hc : 1 ≤ C) (h : pathFamily C N) :
    MainStatement := by
  apply main_of_finite (N := N) hc
  intro n hn
  obtain ⟨S,m,q,p,B,r,v,u,a,b,cq,cp,ep,tq,tp,hm,hB,hB',bs,hr,sl,eq,eb,ab,hv,hu⟩ := h n hn
  have pos : S.Positive := S.positive_of_mass cq.mass cp.mass ep tq tp hm
  let W := S.windows pos
  haveI : IsProbabilityMeasure W.two := W.prob pairSites
  have law : S.Realizes pairSites W.two := (pos pairSites).choose_spec.2
  obtain ⟨hz,h2,hi,he,hs,ht⟩ := S.two_estimates law hr cq cp tq tp eq eb
  exact ⟨W,B,r,v,u,hz,h2,hB,hB',bs,sl,hi,he.trans ab,hs,ht,hv,hu⟩

#print axioms main_of_path
end LongRunVariance.Symbol
