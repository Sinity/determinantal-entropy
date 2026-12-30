import Stationarity
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

open MeasureTheory ProbabilityTheory Filter Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace Innovations
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def vector {ι : Type} (y : ι → Lp ℝ 2 μ) (ω : Ω) : ι → ℝ := fun i => y i ω

lemma measurable_vector {ι : Type} [Fintype ι] (y : ι → Lp ℝ 2 μ) :
    AEMeasurable (vector y) μ :=
  AEMeasurable.of_eval fun i => (Lp.aestronglyMeasurable (y i)).aemeasurable

def joint (x : ℤ → Lp ℝ 2 μ) : Prop :=
  ∀ (k : ℤ) (ι : Type) [Fintype ι] (t : ι → ℤ),
    μ.map (vector (fun i => x (t i))) = μ.map (vector (fun i => x (k+t i)))

lemma projection {ι : Type} [Fintype ι] (y : ι → Lp ℝ 2 μ) (c : ι → ℝ) :
    (μ.map (vector y)).map (fun v => ∑ i, c i * v i) =
      μ.map (⇑(∑ i, c i • y i)) := by
  rw [AEMeasurable.map_map_of_aemeasurable (by apply Measurable.aemeasurable; fun_prop) (measurable_vector y)]
  apply Measure.map_congr
  symm
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  refine EventuallyEq.trans (g := ∑ i, c i • (⇑(y i))) (eventuallyEq_sum fun i _ => Lp.coeFn_smul (c i) (y i)) ?_
  exact Eventually.of_forall fun ω => by simp [Finset.sum_apply, vector]

lemma of_scalar (x : ℤ → Lp ℝ 2 μ) (h : stationary x law) : joint x := by
  classical
  intro k ι inst t
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  let f := fun i : ι => L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)
  let c := fun i => f i 1
  have he : ⇑L = fun v => ∑ i, c i * v i := by
    funext v
    conv => lhs; rw [← L.sum_comp_single]
    apply Finset.sum_congr rfl
    intro i _
    change f i (v i) = f i 1 * v i
    simpa [mul_comm] using map_smul (f i) (v i) (1 : ℝ)
  rw [he, projection, projection]
  have hp := (pairs x k).sum_mem (t := Finset.univ)
    (f := fun i => c i • (x (t i), x (k+t i)))
    (fun i _ => (pairs x k).smul_mem _ (subset_span ⟨t i,rfl⟩))
  have eq := congrArg (fun m : ProbabilityMeasure ℝ => m.val) (h k _ hp)
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd] at eq
  exact congrArg (fun m : Measure ℝ => charFun m 1) eq

lemma to_scalar (x : ℤ → Lp ℝ 2 μ) (h : joint x) : stationary x law := by
  intro k p hp
  unfold pairs at hp
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  have he := congrArg (fun m : Measure (c.support → ℝ) =>
    m.map (fun v => ∑ i : c.support, c i * v i)) (h k c.support (fun i => i.val))
  rw [projection, projection, Finset.univ_eq_attach,
    Finset.sum_attach c.support (fun i => c i • x i),
    Finset.sum_attach c.support (fun i => c i • x (k+i))] at he
  apply Subtype.ext
  simp only [Finsupp.sum, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
  exact he

#print axioms of_scalar
#print axioms to_scalar
end Innovations

namespace Innovations
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def covarianceInvariant (X : ℤ → H) := ∀ k i j : ℤ, ⟪X (k+i), X (k+j)⟫ = ⟪X i, X j⟫

lemma covariance_iff (X : ℤ → H) :
    covarianceInvariant X ↔ stationary X (fun v => ‖v‖) := by
  constructor
  · intro h k p hp
    have Hinner : ∀ q ∈ pairs X k, ∀ r ∈ pairs X k, ⟪q.1,r.1⟫ = ⟪q.2,r.2⟫ := by
      intro q hq
      unfold pairs at hq
      induction hq using Submodule.span_induction with
      | zero => simp
      | add u v _ _ hu hv =>
        intro r hr
        simp [inner_add_left, hu r hr, hv r hr]
      | smul a u _ hu =>
        intro r hr
        simp [real_inner_smul_left, hu r hr]
      | mem q hq =>
        obtain ⟨i,rfl⟩ := hq
        intro r hr
        unfold pairs at hr
        induction hr using Submodule.span_induction with
        | mem r hr => obtain ⟨j,rfl⟩ := hr; exact (h k i j).symm
        | zero => simp
        | add u v _ _ hu hv => simp only [Prod.fst_add, Prod.snd_add, inner_add_right, hu, hv]
        | smul a u _ hu => simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, hu]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [real_inner_self_eq_norm_sq] using Hinner p hp p hp
  · intro h k i j
    have hi : (X i, X (k+i)) ∈ pairs X k := subset_span ⟨i,rfl⟩
    have hj : (X j, X (k+j)) ∈ pairs X k := subset_span ⟨j,rfl⟩
    have ha : ‖X i + X j‖ = ‖X (k+i) + X (k+j)‖ := h k _ ((pairs X k).add_mem hi hj)
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ha, show ‖X i‖ = ‖X (k+i)‖ from h k _ hi, show ‖X j‖ = ‖X (k+j)‖ from h k _ hj]

#print axioms covariance_iff
end Innovations

namespace Innovations
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (b : HilbertBasis ℤ ℝ E)

def shift (i : ℤ) := (b.reindex (Equiv.addLeft i)).repr.trans b.repr.symm

lemma shift_coeff (i j : ℤ) (a : E) :
    b.repr (shift b i a) j = b.repr a (-i+j) := by
  simp only [shift, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
    HilbertBasis.repr_reindex_apply]
  rfl

lemma shift_add (i j : ℤ) (a : E) : shift b i (shift b j a) = shift b (i+j) a := by
  apply b.repr.injective
  ext k
  rw [shift_coeff,shift_coeff,shift_coeff]
  congr 1
  omega

lemma shift_basis (i j : ℤ) : shift b i (b j) = b (i+j) := by
  apply b.repr.injective
  ext k
  rw [shift_coeff,HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
  by_cases h : k = i+j
  · subst k; simp [b.orthonormal.1]
  · rw [b.orthonormal.2 (show -i+k ≠ j by omega), b.orthonormal.2 h]

#print axioms shift_basis
end Innovations

namespace Innovations
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def revTime (x : ℤ → H) := fun i : ℤ => x (-i)

lemma reverse_stat {Y : Type} (x : ℤ → H) (f : H → Y) :
    stationary (revTime x) f ↔ stationary x f := by
  have rule (y : ℤ → H) (h : stationary y f) : stationary (revTime y) f := by
    intro k p hp
    apply h (-k) p
    have Hle : pairs (revTime y) k ≤ pairs y (-k) := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact subset_span ⟨-i, by simp [revTime,add_comm]⟩
    exact Hle hp
  have he : revTime (revTime x) = x := by funext i; simp [revTime]
  exact ⟨fun h => he ▸ rule (revTime x) h,rule x⟩

lemma reverse_recover (x X : ℤ → H) (h : recovers (revTime X) (revTime x)) :
    recovers X x := by
  intro δ hδ
  obtain ⟨s,c,hc⟩ := h δ hδ
  refine ⟨s.map (Equiv.neg ℤ).toEmbedding, fun i => c (-i), fun t => ?_⟩
  simpa [total,Finset.sum_map,revTime,add_comm] using hc (-t)

end Innovations

namespace Innovations
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- For centered variables inner products are covariances and squared norms are
variances. The hypotheses permit zero individual variances and any leading lag. -/
theorem main {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (b : HilbertBasis ℤ ℝ E) (x X : ℤ → Lp ℝ 2 μ) (a : E)
    (hx : Pairwise fun i j => ⟪x i, x j⟫ = 0)
    (hs : ∀ t, HasSum (fun j => b.repr a j • x (t-j)) (X t))
    (d : ℤ) (lead : b.repr a d ≠ 0) (causal : ∀ j : ℤ, j < d → b.repr a j = 0) :
    (joint X ↔ joint x) ∧
    (covarianceInvariant X ↔ ∀ i, ‖x i‖ ^ 2 = ‖x 0‖ ^ 2) ∧
    (joint X ∨ covarianceInvariant X → recovers X x) := by
  have hr : Pairwise fun i j => ⟪revTime x i, revTime x j⟫ = 0 :=
    fun _ _ h => hx (fun e => h (neg_injective e))
  have hg := graph_of_sum b (shift b) (shift_basis b) (revTime x) (revTime X) a
    (fun i => by simpa [revTime,sub_eq_add_neg,add_comm] using hs (-i))
  simp only [HilbertBasis.repr_apply_apply] at lead causal
  have hw := weak b (shift b) (shift_add b) (shift_basis b) (revTime x) (revTime X)
    a hr hg d lead causal
  rw [reverse_stat] at hw
  refine ⟨?_, ?_, ?_⟩
  · have ht := strict b (shift b) (shift_add b) (shift_basis b) (revTime x) (revTime X)
      a hr hg d lead causal
    rw [reverse_stat,reverse_stat] at ht
    exact ⟨fun h => of_scalar x (ht.mp (to_scalar X h)), fun h => of_scalar X (ht.mpr (to_scalar x h))⟩
  · rw [covariance_iff,hw]
    simp only [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    constructor
    · intro h i
      simpa [revTime] using h (-i)
    · intro h i
      simpa [revTime] using h (-i)
  · intro h
    have hn : stationary X (fun v => ‖v‖) :=
      h.elim (fun h => law_norm X (to_scalar X h)) (covariance_iff X).mp
    exact reverse_recover x X (recover b (shift b) (shift_add b) (shift_basis b)
      (revTime x) (revTime X) a hr hg d lead causal
      (same_norm _ ((reverse_stat X _).mpr hn)))

#print axioms main
end Innovations
