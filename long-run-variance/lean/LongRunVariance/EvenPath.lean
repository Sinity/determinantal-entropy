import LongRunVariance.FromPath
import LongRunVariance.SymmetricStep

noncomputable section
namespace LongRunVariance.Symbol
open Real

def flipStep : ℤ ≃ ℤ :=
  ⟨fun i => -i-1,fun i => -i-1,fun _ => by dsimp; omega,fun _ => by dsimp; omega⟩

lemma even_step {q : ℤ → ℝ} {v : ℝ} (m : HasSum q 1)
    (s : HasSum (fun i => q i * step i ^ 2) v) (sym : ∀ i, q (-i-1) = q i) :
    EvenMass q step v := by
  refine ⟨m,s,flipStep,fun i => ⟨sym i,?_⟩⟩
  simp [flipStep,step]
  <;> ring

lemma even_edge {p : ℤ → ℝ} {u : ℝ} (m : HasSum p 1)
    (s : HasSum (fun i => p i * (i:ℝ)^2) u) (sym : ∀ i, p (-i) = p i) :
    EvenMass p (fun k : ℤ => (k:ℝ)) u :=
  ⟨m,s,Equiv.neg ℤ,fun i => ⟨sym i,Int.cast_neg i⟩⟩

/-- It suffices to construct the two arrays of real weights.
The path length may be chosen even, independently of the scale index. -/
theorem of_even_weights {C : ℝ} {N : ℕ} (hc : 1 ≤ C)
    (h : ∀ n : ℕ, N ≤ n → ∃ (m : ℕ) (q p : ℤ → ℝ) (B r v u a b : ℝ),
      HasSum q 1 ∧ HasSum p 1 ∧ (∀ i, q (-i-1) = q i) ∧ (∀ i, p (-i) = p i) ∧
      (∀ i, 0 ≤ p i) ∧ HasSum (fun i => q i * step i ^ 2) v ∧
      HasSum (fun i => p i * (i:ℝ)^2) u ∧
      (∀ s : Fin (m+1) → ℤ, 0 ≤ pathMass q p s) ∧
      0 < B ∧ (∃ k : ℤ, B = k + 1/2) ∧ B^2 ≤ C*n*log n^4 ∧
      0 ≤ r ∧ 9*log n ≤ r*B ∧ ExpBound q step r a ∧
      ExpBound p (fun k : ℤ => (k:ℝ)) r b ∧ a*b*b ≤ (n:ℝ)^3 ∧
      v ≤ C/n ∧ v+2*u ≤ C*n*log n^3) :
    MainStatement := by
  apply main_of_path (N := N) hc
  intro n hn
  obtain ⟨m,q,p,B,r,v,u,a,b,hq,hp,sq,sp,ep,mq,mp,rest⟩ := h n hn
  have x := even_step hq mq sq
  have y := even_edge hp mp sp
  exact ⟨ofEven x y,m,q,p,B,r,v,u,a,b,x.centered,y.centered,ep,x.series_sum,y.series_sum,rest⟩

#print axioms of_even_weights
end LongRunVariance.Symbol
