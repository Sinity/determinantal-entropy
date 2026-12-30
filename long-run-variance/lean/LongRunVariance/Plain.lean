import LongRunVariance.WalkSum

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open AddCircle Finset

lemma series_unique (f : Wave) (h : Summable (fun j => coeff j f)) :
    series (fun j => coeff j f) = f :=
  (AddCircle.hasSum_fourier_series_of_summable (f := f) h).tsum_eq

lemma product_series {a b : ℤ → ℂ} (ha : Summable a) (hb : Summable b) :
    series (convolve a b) = series a * series b := by
  have e : (fun j => coeff j (series a * series b)) = convolve a b :=
    funext (coeff_convolve ha hb)
  have h := series_unique (series a * series b) (by rw [e]; exact convolve_sum ha hb)
  rwa [e] at h

lemma series_point : series (pointMass 0) = 1 := by
  rw [series,tsum_eq_single 0]
  · ext t; simp [pointMass]
  · intro j hj
    ext x; simp [pointMass,hj]

lemma bare_series (ls : List Layer) (v : ℤ → ℂ) (hv : Summable v) :
    Summable (propagate v (ls.map bare)) ∧
    series (propagate v (ls.map bare)) = series v * (ls.map fun l => series l.kernel).prod := by
  induction ls generalizing v with
  | nil => simp [propagate,hv]
  | cons l ls ih =>
    rw [List.map_cons,propagate,show (bare l).step v = convolve l.kernel v from
      funext (bare_step l v)]
    obtain ⟨s,e⟩ := ih _ (convolve_sum l.finite hv)
    refine ⟨s,?_⟩
    rw [e,product_series l.finite hv,List.map_cons,List.prod_cons]
    ring

theorem plain_coefficient {m : ℕ} (ls : Fin m → Layer) (j : ℤ) :
    coeff j (∏ i, series (ls i).kernel) = ∑' v, toEnd (fun i => bare (ls i)) j v := by
  obtain ⟨s,e⟩ := bare_series (List.ofFn ls) (pointMass 0) (hasSum_ite_eq _ _).summable
  have g : (List.ofFn ls).map (fun l => series l.kernel) = List.ofFn (fun i => series (ls i).kernel) := by rw [List.map_ofFn] <;> rfl
  rw [series_point,one_mul,g,List.prod_ofFn] at e
  rw [← propagate_eq,show List.ofFn (fun i => bare (ls i)) = (List.ofFn ls).map bare by rw [List.map_ofFn] <;> rfl]
  rw [← coeff_series s j,e]

#print axioms plain_coefficient
end
end LongRunVariance.Symbol.Propagation
