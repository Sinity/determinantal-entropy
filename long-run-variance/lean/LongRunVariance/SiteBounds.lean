import LongRunVariance.TwoSite
import LongRunVariance.Mass
import LongRunVariance.FiniteOutput

noncomputable section
namespace LongRunVariance.Symbol
open MeasureTheory ProbabilityTheory Real Windows
variable {X Y : Type}

def ExpBound (w x : X → ℝ) (r C : ℝ) :=
  HasSum (fun i => |w i| * exp (r * |x i|)) C

lemma exp_sub {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    exp (r*|x+y|) ≤ exp (r*|x|) * exp (r*|y|) := by
  rw [← exp_add,← mul_add]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le x y) hr)

lemma exp_product {w x : X → ℝ} {u y : Y → ℝ} {r a b : ℝ} (hr : 0 ≤ r)
    (h : ExpBound w x r a) (g : ExpBound u y r b) :
    ∃ c ≤ a*b, ExpBound (weights w u) (values x y) r c := by
  have p := cross_sum h g
  let f (z : X × Y) := |weights w u z| * exp (r * |values x y z|)
  have hp (z) : 0 ≤ f z := by unfold f; positivity
  have le (z : X × Y) : f z ≤ |w z.1| * exp (r * |x z.1|) * (|u z.2| * exp (r * |y z.2|)) := by
    unfold f weights values
    rw [abs_mul,mul_mul_mul_comm |w z.1| (exp _)]
    exact mul_le_mul_of_nonneg_left (exp_sub hr _ _) (by positivity)
  have s := Summable.of_nonneg_of_le hp le p.summable
  exact ⟨∑' z, f z,(s.tsum_le_tsum le p.summable).trans_eq p.tsum_eq,s.hasSum⟩

lemma exp_marginal [Countable X] {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ]
    {w x : X → ℝ} {r a : ℝ} (h : ExpBound w x r a) (hw : Summable w)
    (g : transforms w x (charFun (μ.map first))) :
    Integrable (fun z => exp (r * |coord z|)) μ ∧ (∫ z, exp (r * |coord z|) ∂μ) ≤ a := by
  let f (i : X) := w i * exp (r * |x i|)
  have s : Summable f := by
    apply Summable.of_norm
    simpa only [f,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)] using
      (show Summable (fun i => |w i| * exp (r * |x i|)) from h.summable)
  obtain ⟨hi,he⟩ := projected_moment hw g (fun z => exp (r * |z|)) (by fun_prop) s.hasSum
  exact ⟨hi,he.trans_le ((s.tsum_le_tsum (fun i =>
    mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le) h.summable).trans_eq h.tsum_eq)⟩

#print axioms exp_product
#print axioms exp_marginal

theorem two_estimates (B : Symbol) {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ]
    (law : B.Realizes pairSites μ) {q p : ℤ → ℝ} {v u r a b : ℝ} (hr : 0 ≤ r)
    (cq : Centered q step v) (cp : Centered p (fun k : ℤ => (k:ℝ)) u)
    (tq : transforms q step B.q) (tp : transforms p (fun k : ℤ => (k:ℝ)) B.p)
    (eq : ExpBound q step r a) (ep : ExpBound p (fun k : ℤ => (k:ℝ)) r b) :
    (∀ᵐ z ∂μ, ∃ k : ℤ, coord z = k + 1/2) ∧ MemLp coord 2 μ ∧
    Integrable (fun z => exp (r*|coord z|)) μ ∧
    (∫ z, exp (r*|coord z|) ∂μ) ≤ a*b*b ∧
    Var[coord; μ] = v+2*u ∧ (∫ z, (z 0 + z 1)^2 ∂μ) = 2*v+2*u := by
  have t1 := (tq.add tp).add tp
  have t2 := (tq.add tq).add (tp.add tp)
  rw [← funext (B.single_char law)] at t1
  rw [← funext (B.pair_char law)] at t2
  have c1 := (cq.add cp).add cp
  have c2 := (cq.add cq).add (cp.add cp)
  let S := Set.range (fun k : ℤ => (k:ℝ)+1/2)
  have sup := projected_support c1.mass.summable t1
    (show MeasurableSet S from (Set.countable_range _).measurableSet) (by
      rintro ⟨⟨i,j⟩,k⟩
      refine ⟨i+j+k,?_⟩
      simp only [values,step,Int.cast_add]
      ring)
  obtain ⟨_,m⟩ := projected_moment c1.mass.summable t1 id measurable_id c1.firstMoment
  obtain ⟨hi,sq⟩ := projected_moment c1.mass.summable t1 (fun z => z^2) (by fun_prop) c1.second
  obtain ⟨_,pair⟩ := projected_moment c2.mass.summable t2 (fun z => z^2) (by fun_prop) c2.second
  obtain ⟨c,hc,g⟩ := exp_product hr eq ep
  obtain ⟨d,hd,j⟩ := exp_product hr g ep
  obtain ⟨expint,expval⟩ := exp_marginal j c1.mass.summable t1
  have hb : 0 ≤ b := by
    rw [← ep.tsum_eq]
    exact tsum_nonneg fun _ => by positivity
  have mem : MemLp coord 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_pi_apply (0 : Fin 2)).aestronglyMeasurable).mpr hi
  refine ⟨sup.mono (fun z hz => by obtain ⟨k,hk⟩ := hz; exact ⟨k,hk.symm⟩),mem,expint,expval.trans (hd.trans (mul_le_mul_of_nonneg_right hc hb)),?_,?_⟩
  · change (∫ z, coord z ∂μ) = 0 at m
    change (∫ z, coord z ^ 2 ∂μ) = v+u+u at sq
    rw [variance_eq_sub mem,m]
    change (∫ z, coord z ^ 2 ∂μ) - (0:ℝ)^2 = _
    linarith
  · exact pair.trans (by ring)

#print axioms two_estimates
end LongRunVariance.Symbol
