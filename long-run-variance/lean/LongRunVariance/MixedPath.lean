import LongRunVariance.EdgeClip
import LongRunVariance.StepTail

noncomputable section
namespace LongRunVariance.Symbol
open Real

lemma broad_bound {η C T : ℝ} {A b : ℤ → ℝ} (hl : 0 ≤ η) (hu : η ≤ 1)
    (a : ∀ i, |A i| ≤ C * exp (-|step i|/T))
    (d : ∀ i, |b i| ≤ C * exp (-|step i|/T)) (i : ℤ) :
    |mix η A b i| ≤ C * exp (-|step i|/T) := by
  refine (abs_add_le ((1-η)*A i) (η*b i)).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_nonneg (sub_nonneg.mpr hu)]
  have l := mul_le_mul_of_nonneg_left (a i) (sub_nonneg.mpr hu)
  have r := mul_le_mul_of_nonneg_left (d i) hl
  linarith

/-- The two components may use the same broad tail envelope. Only their
second moments need different scales. -/
theorem of_mixture {C : ℝ} {M : ℕ} (hc : 1 ≤ C)
    (h : ∀ n : ℕ, M ≤ n → 1 ≤ (n:ℝ) ∧ 1 ≤ log n ∧
      ∃ (m : ℕ) (A b : ℤ → ℝ) (L T v u : ℝ),
      1 ≤ L ∧ L^2 ≤ C*n*log n^4 ∧ 1 ≤ T ∧ log n*T ≤ L ∧ 18*C*(1+2*T) ≤ n ∧
      HasSum A 1 ∧ HasSum b 1 ∧ (∀ i, A (-i-1) = A i) ∧ (∀ i, b (-i-1) = b i) ∧
      HasSum (fun i => A i * step i ^ 2) v ∧ HasSum (fun i => b i * step i ^ 2) u ∧
      v ≤ C/n ∧ u ≤ C*T^2 ∧
      (∀ i, |A i| ≤ C * exp (-|step i|/T)) ∧ (∀ i, |b i| ≤ C * exp (-|step i|/T)) ∧
      ∀ c : ℝ, 0 < c → ∀ s : Fin (m+1) → ℤ,
        0 ≤ pathMass (mix (1/(n*T^2)) A b) (fun i => c / cosh ((i:ℝ)/L) ^ log n) s) :
    MainStatement := by
  apply of_cosh_edge (C := 2*C) (M := M) (by linarith)
  intro n hn
  obtain ⟨nt,nl,m,A,b,L,T,v,u,hl,bl,ht,sl,cost,ma,mb,sa,sb,va,vb,hv,hu,ta,tb,hm⟩ := h n hn
  have lp : 0 < L := by linarith
  have tp : 0 < T := by linarith
  have np : 0 < (n:ℝ) := by linarith
  have cp : 0 ≤ C := by linarith
  let η := 1/((n:ℝ)*T^2)
  have hl' : 0 ≤ η := by unfold η; positivity
  have hu' : η ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)*T^2)).mpr
    (one_le_mul_of_one_le_of_one_le nt (one_le_pow₀ ht))
  have g := mixture (η := η) ma mb va vb sa sb
  have sym (i) : mix η A b (-i-1) = mix η A b i := by simp [mix,sa,sb]
  have r : log n/(2*L) ≤ 1/(2*T) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨a,ha,ea⟩ := step_exp tp cp r sym (broad_bound hl' hu' ta tb)
  refine ⟨nt,nl,m,mix η A b,L,_,a,hl,?_,g.mass,sym,g.second,
    mix_second np tp hu' cp hv hu,ea,by linarith,hm⟩
  nlinarith [sq_nonneg L]

#print axioms of_mixture
end LongRunVariance.Symbol
