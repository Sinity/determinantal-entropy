import LongRunVariance.DrawLower

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Set
variable {a δ s t : ℝ}

lemma pair_cover (ha : 0 < a) (f : Wave) (h : ∀ x, 0 ≤ (f x).re)
    (hd : 0 ≤ δ) (hu : 3*δ ≤ a) (b : |s-t| ≤ a-3*δ) :
    δ*localMass f s δ ≤ (drawPair ha f (turn t)).re := by
  obtain ⟨p,q⟩ := abs_le.mp b
  rw [drawPair,ContinuousLinearMap.comp_apply]
  apply draw_window ha (-1) _ (draw_nonneg ha 1 f h) t hd (le_max_left 0 (t-s+δ))
    (by rw [← le_sub_iff_add_le]; exact max_le (by linarith) (by linarith))
  intro x hx
  apply draw_cover ha f h hd
  · linarith [hx.1,le_max_right 0 (t-s+δ)]
  · have g : max 0 (t-s+δ) ≤ t+a-s-2*δ := max_le (by linarith) (by linarith)
    linarith [hx.2]

lemma pair_window (ha : 0 < a) (f : Wave) (h : ∀ x, 0 ≤ (f x).re)
    (hd : 0 ≤ δ) {B l r : ℝ} (hl : 0 ≤ l) (hu : l+δ ≤ a)
    (hr : 0 ≤ r) (hv : r+δ ≤ a)
    (b : ∀ u ∈ Icc l (l+δ), ∀ v ∈ Icc r (r+δ), B ≤ (f (turn (t-u+v))).re) :
    δ*(δ*B) ≤ (drawPair ha f (turn t)).re := by
  rw [drawPair,ContinuousLinearMap.comp_apply]
  apply draw_window ha (-1) _ (draw_nonneg ha 1 f h) t hd hl hu
  intro u h₁
  apply draw_window ha 1 f h _ hd hr hv
  intro v h₂
  simpa only [neg_one_mul,one_mul,sub_eq_add_neg] using b u h₁ v h₂

lemma windows_exist (hd : 0 ≤ δ) (hu : 3*δ ≤ a) {b : ℝ} (hb : δ ≤ b)
    (h : |s-t| ≤ b+(a-3*δ)) :
    ∃ l r, 0 ≤ l ∧ l+δ ≤ a ∧ 0 ≤ r ∧ r+δ ≤ a ∧
      ∀ u ∈ Icc l (l+δ), ∀ v ∈ Icc r (r+δ), |s-(t-u+v)| ≤ b := by
  obtain ⟨p,q⟩ := abs_le.mp h
  let z := max (δ-a) (min (a-δ) (s-t))
  have g : δ-a ≤ z := le_max_left _ _
  have j : z ≤ a-δ := max_le (by linarith) (min_le_left _ _)
  have f : s-t-b+δ ≤ z := le_max_of_le_right (le_min (by linarith) (by linarith))
  have e : z ≤ s-t+b-δ := max_le (by linarith) (min_le_of_right_le (by linarith))
  refine ⟨(a-δ-z)/2,(a-δ+z)/2,by linarith,by linarith,by linarith,by linarith,?_⟩
  intro u hu' v hv'
  rw [abs_le]
  constructor <;> linarith [hu'.1,hu'.2,hv'.1,hv'.2]

#print axioms pair_cover
#print axioms windows_exist
end
end LongRunVariance.Symbol.Propagation
