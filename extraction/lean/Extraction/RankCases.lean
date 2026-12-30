import Extraction.RankLaw

noncomputable section
namespace Extraction
open MeasureTheory List Matrix
variable {I : List Bool} {ρ : ∀ n, Tuple n → ℝ} {w : ℝ → ℝ} {c : ℝ} {k : ℕ}

lemma RankLaw.snoc (h : RankLaw I ρ w c) (a : Tuple k) (t : ℝ) :
    ρ (k+1) (Fin.snoc a t) = ρ (k+1) (Fin.cons t a) := by
  apply h.symm
  rw [Fin.snoc_eq_append,ofFn_fin_append,ofFn_cons,ofFn_cons]
  simpa using (perm_append_comm (l₁ := ofFn a) (l₂ := [t]))

lemma RankLaw.last (h : RankLaw I ρ w c) (size : I.count true = k+2) :
    LastTwo ρ k := by
  refine ⟨h.empty,fun j g => h.above _ (by omega),h.nonneg,h.finite,?_,?_,?_⟩
  · filter_upwards [h.contract k (by omega)] with a ha
    simp_rw [h.snoc,ha,size]
    push_cast
    ring
  · filter_upwards [h.contract (k+1) (by omega)] with a ha
    simp_rw [h.snoc,ha,size]
    push_cast
    ring
  · intro a x y
    apply h.symm
    rw [join_append,join_append,ofFn_fin_append,ofFn_fin_append,two_list,two_list]
    exact (List.Perm.swap _ _ []).append_left _

lemma RankLaw.reversal (h : RankLaw I ρ w c) (a : Tuple k) : ρ k a = ρ k (a ∘ Fin.rev) :=
  h.symm _ _ _ (Fin.revPerm.ofFn_comp_perm a).symm

lemma RankLaw.small (h : RankLaw I ρ w c) (size : I.count true ≤ 1) : Scalar ρ := by
  apply scalar_small ρ (fun t => ρ 1 ![t])
  · apply (h.measurable 1).comp
    apply measurable_pi_iff.mpr
    intro i
    rw [Subsingleton.elim i 0]
    exact measurable_id
  · filter_upwards with a
    rw [show ![a 0] = a by funext i; rw [Subsingleton.elim i 0]; rfl]
  · exact fun j => h.above _ (by omega)

lemma full_top (h : TopLaw (replicate k true) ρ w c) (v : Tuple k) :
    ρ k v = c * density w v := by
  let a := v ∘ _root_.Tuple.sort v
  let L : List (Rank 0 0) := (ofFn a).map Rank.fixed
  have lab : L.Perm (Rank.labels v 0 0) := by
    simpa [Rank.labels,L] using ((_root_.Tuple.sort v).ofFn_comp_perm v).map
      (Rank.fixed (p := 0) (q := 0))
  have mask : L.map Rank.kept = replicate k true := by
    simp [L,List.map_map,Function.comp_def,Rank.kept,ofFn_const]
  have val (u z : Tuple 0) : L.map (Rank.value u z) = ofFn a := by
    simp [L,List.map_map,Function.comp_def,Rank.value]
  have mono : Monotone a := _root_.Tuple.monotone_sort v
  rw [h v L lab mask ⟨0,0,by rw [val]; exact mono.sortedLE_ofFn.pairwise⟩]
  simp_rw [val,ordered_list]
  have g : ordered w a = density w a := by
    by_cases q : Function.Injective a
    · exact if_pos (mono.strictMono_of_injective q)
    rw [ordered,density,show (vandermonde a).det = 0 from
      not_not.mp (mt det_vandermonde_ne_zero_iff.mp q)]
    simp
  haveI : IsProbabilityMeasure (volume : Measure (Tuple 0)) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)))
    rw [Measure.pi_of_empty]
    infer_instance
  simp [g,a,density_perm]

#print axioms RankLaw.last
#print axioms RankLaw.small
#print axioms full_top
end Extraction
