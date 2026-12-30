import Markov
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Function.L2Space

open scoped RealInnerProductSpace
open Submodule
noncomputable section
namespace Innovations
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def total (x : ℤ → H) (s : Finset ℤ) (c : ℤ → ℝ) := ∑ i ∈ s, c i • x i

lemma energy (x : ℤ → H) (hx : Pairwise fun i j => ⟪x i, x j⟫ = 0)
    (s : Finset ℤ) (c : ℤ → ℝ) :
    ‖total x s c‖^2 = ∑ i ∈ s, c i ^ 2 * ‖x i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, total, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  · intro j _ h
    rw [real_inner_smul_left, real_inner_smul_right, hx h.symm, mul_zero, mul_zero]

def graph (b : HilbertBasis ℤ ℝ E) (x : ℤ → H) :=
  (span ℝ (Set.range fun i => (b i, x i))).topologicalClosure

lemma bound (b : HilbertBasis ℤ ℝ E) (x : ℤ → H)
    (hx : Pairwise fun i j => ⟪x i, x j⟫ = 0)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖x i‖ ≤ C)
    (p : E × H) (hp : p ∈ graph b x) : ‖p.2‖ ≤ C * ‖p.1‖ := by
  have hc : IsClosed {z : E × H | ‖z.2‖ ≤ C * ‖z.1‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (span ℝ (Set.range fun i => (b i, x i)) : Set (E × H)))
    ?_ hc hp
  intro z hz
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  simp only [Set.mem_ofPred_eq, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
  change ‖total x c.support c‖ ≤ C * ‖total b c.support c‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, energy x hx, energy b b.orthonormal.2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [b.orthonormal.1 i, one_pow, mul_one, mul_comm (C^2)]
  gcongr
  exact h i

lemma coordinate (b : HilbertBasis ℤ ℝ E) (x : ℤ → H)
    (hx : Pairwise fun i j => ⟪x i, x j⟫ = 0)
    (p : E × H) (hp : p ∈ graph b x) (i : ℤ) :
    ⟪x i, p.2⟫ = ⟪b i, p.1⟫ * ‖x i‖^2 := by
  have hc : IsClosed {z : E × H | ⟪x i, z.2⟫ = ⟪b i, z.1⟫ * ‖x i‖^2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (span ℝ (Set.range fun i => (b i, x i)) : Set (E × H)))
    ?_ hc hp
  intro z hz
  change ⟪x i, z.2⟫ = ⟪b i, z.1⟫ * ‖x i‖^2
  change z ∈ span ℝ (Set.range fun j => (b j, x j)) at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    by_cases h : i = j
    · subst j; simp [b.orthonormal.1]
    · simp [hx h, b.orthonormal.2 h]
  | zero => simp
  | add u v _ _ hu hv => simp [inner_add_right, hu, hv, add_mul]
  | smul a u _ hu => simp [real_inner_smul_right, hu, mul_assoc]

variable (b : HilbertBasis ℤ ℝ E) (U : ℤ → E ≃ₗᵢ[ℝ] E)
  (add : ∀ i j z, U i (U j z) = U (i+j) z)
  (basis : ∀ i j, U i (b j) = b (i+j))
  (x X : ℤ → H) (a : E)
  (hx : Pairwise fun i j => ⟪x i, x j⟫ = 0)
  (filtering : ∀ i, (U i a, X i) ∈ graph b x)

include hx filtering basis in
lemma bounded (d : ℤ) (lead : ⟪b d, a⟫ ≠ 0) (hn : ∀ i, ‖X i‖ = ‖X 0‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ‖x i‖ ≤ C := by
  refine ⟨‖X 0‖ / |⟪b d, a⟫| + 1, by positivity, fun i => ?_⟩
  have eq := coordinate b x hx _ (filtering (i-d)) i
  have he : ⟪b i, U (i-d) a⟫ = ⟪b d, a⟫ := by
    simpa only [basis, sub_add_cancel] using (U (i-d)).inner_map_map (b d) a
  change ⟪x i, X (i-d)⟫ = ⟪b i, U (i-d) a⟫ * ‖x i‖^2 at eq
  have h := abs_real_inner_le_norm (x i) (X (i-d))
  rw [eq, he, abs_mul, abs_of_nonneg (sq_nonneg ‖x i‖), hn] at h
  apply le_add_of_le_of_nonneg _ zero_le_one
  rw [le_div_iff₀ (abs_pos.mpr lead)]
  by_cases hi : x i = 0
  · simp [hi]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hi)
  nlinarith only [h]

def recovers (source target : ℤ → H) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ s : Finset ℤ, ∃ c : ℤ → ℝ, ∀ t : ℤ,
    ‖total (fun i => source (t+i)) s c - target t‖ < δ

include hx add in
lemma approximate (C : ℝ) (hC : 0 < C) (h : ∀ i, ‖x i‖ ≤ C)
    (source target : ℤ → H) (u v : E)
    (hs : ∀ i, (U i u, source i) ∈ graph b x)
    (ht : ∀ i, (U i v, target i) ∈ graph b x)
    (hv : v ∈ (span ℝ (Set.range fun i => U i u)).topologicalClosure) :
    recovers source target := by
  intro δ hδ
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp
    (show v ∈ closure (span ℝ (Set.range fun i => U i u) : Set E) from hv)
    (δ / C) (by positivity)
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
  refine ⟨c.support, c, fun t => ?_⟩
  let w := total (fun i => U i u) c.support c
  have Hs : (U t w, total (fun i => source (t+i)) c.support c) ∈ graph b x := by
    have H := (graph b x).sum_mem (t := c.support)
      (f := fun i => c i • (U (t+i) u, source (t+i))) (fun i _ => (graph b x).smul_mem _ (hs _))
    convert H using 1
    ext <;> simp [w, total, Prod.fst_sum, Prod.snd_sum, add]
  have H := bound b x hx C hC.le h _ ((graph b x).sub_mem Hs (ht t))
  refine H.trans_lt ?_
  change C * ‖U t w - U t v‖ < δ
  rw [← map_sub, LinearIsometryEquiv.norm_map, mul_comm, ← lt_div_iff₀ hC]
  rw [dist_comm, dist_eq_norm] at hd
  exact hd

lemma generator (i : ℤ) : (b i, x i) ∈ graph b x :=
  (span ℝ (Set.range fun j => (b j, x j))).le_topologicalClosure
    (subset_span (Set.mem_range_self i))

include hx add basis filtering in
theorem recover (d : ℤ) (lead : ⟪b d, a⟫ ≠ 0) (causal : ∀ i : ℤ, i < d → ⟪b i, a⟫ = 0)
    (hn : ∀ i, ‖X i‖ = ‖X 0‖) : recovers X x := by
  obtain ⟨C,hC,h⟩ := bounded b U basis x X a hx filtering d lead hn
  let B := b.reindex (Equiv.addRight d).symm
  have hB (i : ℤ) : B i = b (i+d) := by
    rw [HilbertBasis.reindex_apply]; rfl
  have hU (i j : ℤ) : U i (B j) = B (i+j) := by
    rw [hB,hB,basis,add_assoc]
  have hl : ⟪B 0, a⟫ ≠ 0 := by rw [hB,zero_add]; exact lead
  have hc : ∀ i : ℤ, i < 0 → ⟪B i, a⟫ = 0 := by
    intro i hi
    rw [hB]; exact causal _ (by omega)
  have hd := dense B U add hU a hl hc
  exact approximate b U add x hx C hC h X x a (b 0) filtering
    (fun i => by rw [basis,add_zero]; exact generator b x i)
    (by rw [hd]; trivial)

def pairs (y : ℤ → H) (k : ℤ) := span ℝ (Set.range fun i => (y i, y (k+i)))

def stationary {Y : Type} (y : ℤ → H) (f : H → Y) : Prop :=
  ∀ k : ℤ, ∀ p ∈ pairs y k, f p.1 = f p.2

lemma pass {Y : Type} [TopologicalSpace Y] [T2Space Y] (f : H → Y) (hf : Continuous f)
    (hr : recovers X x) (h : stationary X f) : stationary x f := by
  intro k p hp
  have inclusion : pairs x k ≤ (pairs X k).topologicalClosure := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Metric.mem_closure_iff.mpr
    intro δ hδ
    obtain ⟨s,c,hs⟩ := hr δ hδ
    refine ⟨∑ j ∈ s, c j • (X (i+j), X (k+(i+j))), ?_, ?_⟩
    · exact (pairs X k).sum_mem fun j _ => (pairs X k).smul_mem _ (subset_span ⟨i+j,rfl⟩)
    · rw [dist_comm, Prod.dist_eq, max_lt_iff]
      simpa only [dist_eq_norm, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
        total, add_assoc] using And.intro (hs i) (hs (k+i))
  exact closure_minimal (s := (pairs X k : Set (H × H))) (fun z hz => h k z hz)
    (isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)) (inclusion hp)

lemma same_norm (hn : stationary X (fun v => ‖v‖)) (i : ℤ) : ‖X i‖ = ‖X 0‖ := by
  simpa using (hn i (X 0, X (i+0)) (subset_span ⟨0,rfl⟩)).symm

lemma flat (hn : ∀ i, ‖x i‖ = ‖x 0‖)
    (ho : Pairwise fun i j => ⟪x i, x j⟫ = 0) : stationary x (fun v => ‖v‖) := by
  intro k p hp
  unfold pairs at hp
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  simp only [Finsupp.sum, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd]
  change ‖total x c.support c‖ = ‖total (fun i => x (k+i)) c.support c‖
  have hk : Pairwise fun i j => ⟪x (k+i), x (k+j)⟫ = 0 :=
    fun _ _ h => ho (fun he => h (add_left_cancel he))
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [energy x ho, energy _ hk]
  exact Finset.sum_congr rfl fun i _ => by rw [hn i, hn (k+i)]

include hx add basis filtering in
lemma forward (hn : ∀ i, ‖x i‖ = ‖x 0‖) : recovers x X := by
  apply approximate b U add x hx (‖x 0‖ + 1) (by positivity)
    (fun i => by rw [hn i]; linarith) x X (b 0) a _ filtering
  · simp only [basis,add_zero,b.dense_span]; trivial
  · intro i
    rw [basis,add_zero]
    exact generator b x i

include hx add basis filtering in
theorem weak (d : ℤ) (lead : ⟪b d, a⟫ ≠ 0) (causal : ∀ i : ℤ, i < d → ⟪b i, a⟫ = 0) :
    stationary X (fun v => ‖v‖) ↔ ∀ i, ‖x i‖ = ‖x 0‖ := by
  constructor
  · intro h
    have hr := recover b U add basis x X a hx filtering d lead causal (same_norm X h)
    exact same_norm x (pass x X _ continuous_norm hr h)
  · intro h
    exact pass X x _ continuous_norm (forward b U add basis x X a hx filtering h) (flat x h hx)

#print axioms weak
#print axioms recover
end Innovations

open MeasureTheory ProbabilityTheory Filter Topology
namespace Innovations
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def law (v : Lp ℝ 2 μ) : ProbabilityMeasure ℝ :=
  ⟨μ.map v, (Measure.isProbabilityMeasure_map_iff ((Lp.aestronglyMeasurable v).aemeasurable)).mpr inferInstance⟩

lemma continuous_law : Continuous (law (μ := μ)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have h := tendstoInMeasure_of_tendsto_Lp (μ := μ) (g := v)
    (show Tendsto (fun w => w) (𝓝 v) (𝓝 v) from tendsto_id)
  exact (h.tendstoInDistribution_of_aemeasurable
    (fun w => (Lp.aestronglyMeasurable w).aemeasurable) ((Lp.aestronglyMeasurable v).aemeasurable)).tendsto

lemma law_norm (y : ℤ → Lp ℝ 2 μ) (h : stationary y law) :
    stationary y (fun v => ‖v‖) := by
  intro k p hp
  have he : IdentDistrib (⇑p.1) (⇑p.2) μ μ :=
    ⟨(Lp.aestronglyMeasurable _).aemeasurable, (Lp.aestronglyMeasurable _).aemeasurable, congrArg (fun m : ProbabilityMeasure ℝ => m.val)
      (h k p hp)⟩
  exact congrArg ENNReal.toReal (he.eLpNorm_eq 2)

theorem strict {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (b : HilbertBasis ℤ ℝ E) (U : ℤ → E ≃ₗᵢ[ℝ] E)
    (add : ∀ i j z, U i (U j z) = U (i+j) z)
    (basis : ∀ i j, U i (b j) = b (i+j))
    (x X : ℤ → Lp ℝ 2 μ) (a : E)
    (hx : Pairwise fun i j => ⟪x i, x j⟫ = 0)
    (filtering : ∀ i, (U i a, X i) ∈ graph b x)
    (d : ℤ) (lead : ⟪b d, a⟫ ≠ 0) (causal : ∀ i : ℤ, i < d → ⟪b i, a⟫ = 0) :
    stationary X law ↔ stationary x law := by
  constructor
  · intro h
    exact pass x X law continuous_law
      (recover b U add basis x X a hx filtering d lead causal (same_norm X (law_norm X h))) h
  · intro h
    exact pass X x law continuous_law
      (forward b U add basis x X a hx filtering (same_norm x (law_norm x h))) h

#print axioms strict
end Innovations

namespace Innovations
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem graph_of_sum (b : HilbertBasis ℤ ℝ E) (U : ℤ → E ≃ₗᵢ[ℝ] E)
    (basis : ∀ i j, U i (b j) = b (i+j)) (x X : ℤ → H) (a : E)
    (hs : ∀ i, HasSum (fun j => b.repr a j • x (i+j)) (X i))
    (i : ℤ) : (U i a, X i) ∈ graph b x := by
  have ha := (b.hasSum_repr a).mapL (U i).toContinuousLinearEquiv.toContinuousLinearMap
  have he : HasSum (fun j => b.repr a j • b (i+j)) (U i a) := by
    simpa only [map_smul, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, basis] using ha
  have ht := he.prodMk (hs i)
  apply (isClosed_topologicalClosure _).mem_of_tendsto ht
  exact Filter.Eventually.of_forall fun s =>
    (graph b x).sum_mem fun j _ => (graph b x).smul_mem _ (generator b x _)

#print axioms graph_of_sum
end Innovations
