import Mathlib.MeasureTheory.Measure.Haar.Unique
import Extraction.Factorial
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
namespace Extraction
open MeasureTheory Set
variable {ρ : ∀ n, Tuple n → ℝ} {k : ℕ}

def reflected (ρ : ∀ n, Tuple n → ℝ) (n : ℕ) (a : Tuple n) := ρ n (-a)

lemma neg_snoc (a : Tuple k) (x : ℝ) :
    -(Fin.snoc a x : Tuple (k+1)) = Fin.snoc (-a) (-x) := Fin.comp_snoc Neg.neg a x

lemma neg_volume (n : ℕ) : MeasurePreserving (fun a : Tuple n => -a) volume volume :=
  measurePreserving_pi (fun _ : Fin n => (volume : Measure ℝ)) (fun _ => (volume : Measure ℝ))
    (f := fun _ => Neg.neg) (fun _ => Measure.measurePreserving_neg volume)

lemma LastTwo.reflect (h : LastTwo ρ k) : LastTwo (reflected ρ) k := by
  refine ⟨fun _ => h.empty _,fun j hj =>
    (neg_volume j).quasiMeasurePreserving.ae (h.above j hj),
    fun _ _ => h.nonneg _ _,fun j =>
    (neg_volume j).integrable_comp_of_integrable (h.finite j),?_,?_,?_⟩
  · filter_upwards [(neg_volume k).quasiMeasurePreserving.ae h.two] with a ha
    simp only [reflected,neg_snoc]
    exact (integral_neg_eq_self (fun x : ℝ => ρ (k+1) (Fin.snoc (-a) x)) volume).trans ha
  · filter_upwards [(neg_volume (k+1)).quasiMeasurePreserving.ae h.one] with a ha
    simp only [reflected,neg_snoc]
    exact (integral_neg_eq_self (fun x : ℝ => ρ (k+2) (Fin.snoc (-a) x)) volume).trans ha
  · intro a x y
    simpa only [last_pair,reflected,neg_snoc] using h.swap (-a) (-x) (-y)

set_option maxHeartbeats 600000 in
lemma Scalar.reflect (h : Scalar ρ) : Scalar (reflected ρ) := by
  obtain ⟨K,m,d,r⟩ := h
  refine ⟨fun x y => K (-x) (-y),m.comp (measurable_fst.neg.prodMk measurable_snd.neg),
    d.comp measurable_neg,fun j => ?_⟩
  filter_upwards [(neg_volume (j+1)).quasiMeasurePreserving.ae (r j)] with a ha
  exact ha

lemma reflect_moment (w : ℝ → ℝ) (i : ℕ)
    (hi : Integrable (fun z : ℝ => z^i * w z)) :
    Integrable (fun z : ℝ => z^i * w (-z)) := by
  have g := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hi
  apply (g.const_mul ((-1 : ℝ)^i)).congr
  filter_upwards with z
  simp only [Function.comp_apply,← mul_assoc,← mul_pow,neg_one_mul,neg_neg]

#print axioms LastTwo.reflect
#print axioms Scalar.reflect
#print axioms reflect_moment
end Extraction
