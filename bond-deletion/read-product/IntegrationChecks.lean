import ReadProduct.Bits
import ReadProduct.Extremes

open ReadProduct
namespace IntegrationChecks

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Preorder Ω]
  {p : Ω → ℝ} {w : ι → ℝ} {f : Finset ι → ℝ} {X : Ω → ι → ℝ}
  (hp : ∀ t, 0 < p t) (hprob : ∑ t, p t = 1)
  (hassoc : ∀ u v : Ω → ℝ, Antitone u → Antitone v →
    (∑ t, p t * u t) * (∑ t, p t * v t) ≤ ∑ t, p t * (u t * v t))
  (hf : Monotone f) (hw : ∀ i, 0 < w i) (hX : Monotone X)
  (hmem : ∀ t, X t ∈ Set.Icc 0 1)

include hp hprob hassoc hf hw hX hmem

theorem whole (hs : ∑ i, w i ≤ 1) :
    (∑ t, p t * bitExtension f w (X t)) ≤ bitExtension f w (fun i => ∑ t, p t * X t i) :=
  associated_jensen hp hprob hassoc (continuousOn_bitExtension f hw)
    (faceTest_bitExtension hf hw hs) hX hmem

theorem readers {s : Finset ι} (hs : ∑ i ∈ s, w i ≤ 1) {c : ι → ℝ} (hc : c ∈ Set.Icc 0 1) :
    (∑ t, p t * bitExtension f w (s.piecewise (X t) c)) ≤
      bitExtension f w (s.piecewise (fun i => ∑ t, p t * X t i) c) :=
  associated_jensen hp hprob hassoc (continuousOn_bitExtension_piecewise s f hw c)
    (faceTest_bitExtension_piecewise hf hw hs hc) hX hmem

end IntegrationChecks

#print axioms IntegrationChecks.whole
#print axioms IntegrationChecks.readers
