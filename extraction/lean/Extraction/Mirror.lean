import Extraction.Flip
import Extraction.Reflect

noncomputable section
namespace Extraction
open MeasureTheory Set
variable {n m k l u : ℕ}

def mirror (n : ℕ) : Tuple n ≃ᵐ Tuple n :=
  (MeasurableEquiv.neg (Tuple n)).trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm).symm

lemma mirror_apply (a : Tuple n) : mirror n a = flipRank a := by
  funext i
  exact Equiv.piCongrLeft_symm_apply (fun _ => ℝ) Fin.revPerm (-a) i

lemma mirror_volume (n : ℕ) : MeasurePreserving (mirror n) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) Fin.revPerm).symm.comp (neg_volume n)

lemma block_reflect (w : ℝ → ℝ) (v : Tuple m) :
    blockMarginal l u w (flipRank v) = blockMarginal u l (fun x => w (-x)) v := by
  let e : (Tuple u × Tuple l) ≃ᵐ (Tuple l × Tuple u) :=
    MeasurableEquiv.prodComm.trans ((mirror l).prodCongr (mirror u))
  have g : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    ((mirror_volume l).prod (mirror_volume u)).comp Measure.measurePreserving_swap
  rw [blockMarginal,blockMarginal,← g.integral_comp']
  apply integral_congr_ae
  filter_upwards with z
  change ordered w (sandwich (flipRank v) (mirror l z.2,mirror u z.1)) = _
  rw [mirror_apply,mirror_apply,ordered_flip w v z]

theorem proper_block {ρ : ∀ n, Tuple n → ℝ} (h : LastTwo ρ k)
    {J : Set ℝ} [jo : J.OrdConnected] (o : IsOpen J) (p : J.Nonempty)
    (w : ℝ → ℝ) (hw : ∀ t, 0 ≤ w t) (hp : ∀ t ∈ J, 0 < w t)
    {c : ℝ} (hc : 0 < c) (proper : 0 < l+u)
    (moment : ∀ i ≤ 2*(tailSize k l u-1), Integrable (fun z : ℝ => z^i * w z))
    (top : ∀ v ∈ pack (k+2) J, ρ (k+2) v = c * blockMarginal l u w v)
    (symm : ∀ v, ρ (k+2) v = ρ (k+2) (v ∘ Fin.rev)) : ¬ Scalar ρ := by
  by_cases hu : 0 < u
  · exact block_above h o p w hw hp hc l hu moment top
  intro s
  let T := Neg.neg ⁻¹' J
  haveI : T.OrdConnected := jo.preimage_anti (fun _ _ h => neg_le_neg h)
  have g : T.Nonempty := by
    obtain ⟨x,hx⟩ := p
    exact ⟨-x,show - -x ∈ J by simpa⟩
  apply block_above h.reflect (show IsOpen T from o.preimage continuous_neg) g
    (fun x => w (-x)) (fun _ => hw _) (fun _ h => hp _ h) hc u (u := l) (by omega) _ _ s.reflect
  · intro i hi
    rw [show tailSize k u l = tailSize k l u by unfold tailSize; omega] at hi
    exact reflect_moment w i (moment i hi)
  · intro v hv
    have q : flipRank v ∈ pack (k+2) J := ⟨(flip_strict v).mpr hv.1,fun i => hv.2 (Fin.rev i)⟩
    rw [reflected,symm,show (-v) ∘ Fin.rev = flipRank v by rfl,top _ q,block_reflect]

#print axioms proper_block
end Extraction
