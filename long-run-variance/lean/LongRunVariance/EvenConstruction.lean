import LongRunVariance.EvenScale

noncomputable section
namespace LongRunVariance.Symbol
open Real Filter

def edgeWeight (K : ℝ) (t : ℕ) (c : ℝ) (i : ℤ) :=
  c / cosh ((i:ℝ)/edgeScale K t) ^ log t

/-- All estimates refer to the paper's even path length t. -/
def StepInput (C K : ℝ) (t : ℕ) : Prop :=
  let T := broadScale K t
  ∃ (A b : ℤ → ℝ) (v u : ℝ),
    HasSum A 1 ∧ HasSum b 1 ∧ (∀ i, A (-i-1) = A i) ∧ (∀ i, b (-i-1) = b i) ∧
    HasSum (fun i => A i * step i ^ 2) v ∧ HasSum (fun i => b i * step i ^ 2) u ∧
    v ≤ C/t ∧ u ≤ C*T^2 ∧
    (∀ i, |A i| ≤ C * exp (-|step i|/T)) ∧ (∀ i, |b i| ≤ C * exp (-|step i|/T)) ∧
    ∀ c : ℝ, 0 < c → ∀ s : Fin ((t-1)+1) → ℤ,
      0 ≤ pathMass (mix (1/(t*T^2)) A b) (edgeWeight K t c) s

theorem of_even_construction {C K : ℝ} (hc : 1 ≤ C) (hk : 1 ≤ K) (hkc : K^2 ≤ C)
    (h : ∀ᶠ t : ℕ in atTop, Even t → StepInput C K t) : MainStatement := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((scales hc hk hkc).and h)
  obtain ⟨D,hD⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1))
  apply of_even_weights (C := 16000*C) (N := max 2 (max D M)) (by linarith)
  intro n hn
  let t := 2*n
  let L := edgeScale K t
  let T := broadScale K t
  have nt : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have nt' : (t:ℝ) = 2*(n:ℝ) := by simp [t]
  have nl : 1 ≤ log n := hD n (by omega)
  obtain ⟨⟨tt,tl,hl,bl,ht,sl,cost⟩,inp⟩ := hM t (by unfold t; omega)
  obtain ⟨A,b,v,u,ma,mb,sa,sb,va,vb,hv,hu,ta,tb,hm⟩ := inp (even_two_mul n)
  have lp : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have tp : 0 < T := lt_of_lt_of_le zero_lt_one ht
  have np : 0 < (t:ℝ) := by linarith
  have cp : 0 ≤ C := by linarith
  let η := 1/((t:ℝ)*T^2)
  have hl' : 0 ≤ η := by unfold η; positivity
  have hu' : η ≤ 1 := (div_le_one (by positivity : 0 < (t:ℝ)*T^2)).mpr
    (one_le_mul_of_one_le_of_one_le tt (one_le_pow₀ ht))
  have g := mixture (η := η) ma mb va vb sa sb
  have sym (i) : mix η A b (-i-1) = mix η A b i := by simp [mix,sa,sb]
  have r : log t/(2*L) ≤ 1/(2*T) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    change log t*T ≤ L at sl
    linarith
  obtain ⟨a,ha,ea⟩ := step_exp tp cp r sym (broad_bound hl' hu' ta tb)
  obtain ⟨c,pc,mp⟩ := edge_normalizer lp tl
  obtain ⟨ep,sp,⟨p,hp,m2⟩,⟨d,hd,ed⟩⟩ := edge_estimates lp tl pc.le mp (fun _ => rfl)
  obtain ⟨B,hB,k,bB,rB⟩ := clip_height hl tl
  have nn : 0 ≤ d := by
    unfold ExpBound at ed
    rw [← ed.tsum_eq]
    exact tsum_nonneg fun _ => by positivity
  have mixv := mix_second np tp hu' cp hv hu
  obtain ⟨bs,rs,vs,us⟩ := doubled_bounds hc nt nl nt' bB rB bl mixv hp
  have ax : a ≤ (t:ℝ)/72 := by change 144*C*(1+2*T) ≤ (t:ℝ) at cost; linarith
  have z : 0 < log t := by linarith
  exact ⟨t-1,mix η A b,edgeWeight K t c,B,log t/(2*L),_,p,a,d,g.mass,mp,sym,sp,ep,
    g.second,m2,hm c pc,hB,k,bs,by positivity,rs,ea,ed,
    doubled_exp (by linarith) nt' tl ax nn hd,vs,us⟩

#print axioms of_even_construction
end LongRunVariance.Symbol
