import Extraction.Collision
import Extraction.Factorial

noncomputable section
namespace Extraction
open MeasureTheory Set Matrix Filter Topology
variable {k r : ℕ} {ρ : ∀ n, Tuple n → ℝ}

lemma positive_square {T : Set ℝ} (o : IsOpen T) {t : ℝ} (ht : t ∈ T)
    {G : ℝ → ℝ → ℝ} (g : ContinuousOn (Function.uncurry G) (T ×ˢ T)) (h : 0 < G t t) :
    ∃ S : Set ℝ, IsOpen S ∧ t ∈ S ∧ S ⊆ T ∧ ∀ x ∈ S, ∀ y ∈ S, 0 < G x y := by
  have ct := g.continuousAt ((o.prod o).mem_nhds (show (t,t) ∈ T ×ˢ T from ⟨ht,ht⟩))
  have p : {z : ℝ × ℝ | 0 < G z.1 z.2} ∈ 𝓝 (t,t) :=
    ct.preimage_mem_nhds (lt_mem_nhds h)
  obtain ⟨U,V,ou,u,ov,v,s⟩ := mem_nhds_prod_iff'.mp p
  exact ⟨T ∩ (U ∩ V),o.inter (ou.inter ov),⟨ht,u,v⟩,inter_subset_left,
    fun x hx y hy => s (show (x,y) ∈ U ×ˢ V from ⟨hx.2.1,hy.2.2⟩)⟩

theorem scalar_gap_impossible (h : LastTwo ρ k) (hr : 1 ≤ r)
    (good : Set (Tuple k)) (hg : volume good ≠ 0)
    (localLaw : ∀ a ∈ good, ∃ (T : Set ℝ) (t : ℝ) (G : ℝ → ℝ → ℝ),
      IsOpen T ∧ t ∈ T ∧ ContinuousOn (Function.uncurry G) (T ×ˢ T) ∧ 0 < G t t ∧
      ∀ x ∈ T, ∀ y ∈ T, x < y → lastPair ρ a x y = (y-x)^((r+2)*(r+1)+r) * G x y) :
    ¬ Scalar ρ := by
  apply exclude_scalar h.empty h.above good hg
  filter_upwards [h.all_bounds] with a bounds
  intro ag
  obtain ⟨T,t,G,o,ht,g,hp,law⟩ := localLaw a ag
  obtain ⟨S,os,ts,st,ps⟩ := positive_square o ht g hp
  obtain ⟨hn,hf,hz,ho⟩ := window_properties os ⟨t,ts⟩
  letI := hn
  letI := hf
  letI := ho
  specialize bounds S os.measurableSet
  have pos (x y : S) (hy : x < y) : 0 < lastPair ρ a x y := by
    rw [law _ (st x.property) _ (st y.property) hy]
    exact mul_pos (pow_pos (sub_pos.mpr (show x.val < y.val from hy)) _) (ps _ x.property _ y.property)
  refine ⟨S,os.measurableSet,hn,hf,hz,?_,bounds.1,bounds.2.1,bounds.2.2,?_⟩
  · intro x y he
    rcases lt_or_gt_of_ne he with e|e
    · exact pos x y e
    rw [h.swap]
    exact pos y x e
  intro d A R C K pin
  apply pin.no_collision (G := fun x y => G x y / ρ k a) os ⟨t,ts⟩ hr _
    (div_pos hp d).ne'
  · intro x y e
    rw [pinnedPair,law _ (st x.property) _ (st y.property) e,mul_div_assoc]
  · have c : Continuous (fun z : S × S => G z.1 z.2) :=
      g.comp_continuous (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val)
        (fun z => ⟨st z.1.property,st z.2.property⟩)
    exact c.div_const _

#print axioms scalar_gap_impossible
end Extraction
