import LongRunVariance.Extension
import LongRunVariance.ExpLoss

open MeasureTheory ProbabilityTheory Real
noncomputable section
namespace LongRunVariance.Windows

def two (W : Windows) := W.law (fun i : Fin 2 => (i.val : ℤ))
def adjacent (j : ℤ) (x : Path) (i : Fin 2) := x (i.val + j)

lemma adjacent_measurable (j : ℤ) : Measurable (adjacent j) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem two_map (W : Windows) (j : ℤ) : W.output.map (adjacent j) = W.two :=
  (W.finite (fun i : Fin 2 => (i.val : ℤ) + j)).trans (W.shift _ j)

def coord (z : Fin 2 → ℝ) := z 0

lemma shift_coord (j : ℤ) : coord ∘ adjacent j = fun x => x j := by
  funext x; simp [coord,adjacent]

theorem admissible (W : Windows)
    (half : ∀ᵐ z ∂W.two, ∃ k : ℤ, coord z = k + 1/2)
    (l2 : MemLp coord 2 W.two) :
    Admissible W.output (fun i x => x i) := by
  have mc : Measurable coord := measurable_pi_apply _
  refine ⟨fun i => measurable_pi_apply _,?_,?_,?_,?_,W.separated_sets⟩
  · intro j
    rw [← W.two_map j] at half
    have h := ae_of_ae_map (adjacent_measurable j).aemeasurable half
    simpa [coord,adjacent] using h
  · intro j
    rw [← W.two_map j] at l2
    simpa only [shift_coord] using l2.comp_of_map (adjacent_measurable j).aemeasurable
  · intro j
    have h := integral_map (μ := W.output)
      (show Measurable (fun x : Path => fun i => -x i) by fun_prop).aemeasurable
      (show Measurable (fun x : Path => x j) from measurable_pi_apply _).aestronglyMeasurable
    rw [show W.output.map (fun x i => -x i) = W.output from W.symmetric,integral_neg] at h
    linarith
  · intro k
    change W.output.map (fun x i => x (i+k)) = W.output.map id
    rw [Measure.map_id,W.stationary]

def finiteFamily (C : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → ∃ (W : Windows) (B r v p : ℝ),
    (∀ᵐ z ∂W.two, ∃ k : ℤ, coord z = k + 1/2) ∧ MemLp coord 2 W.two ∧
    0 < B ∧ (∃ k : ℤ, B = k + 1/2) ∧ B^2 ≤ C*n*log n^4 ∧
    9*log n ≤ r*B ∧ Integrable (fun z => exp (r*|coord z|)) W.two ∧
    (∫ z, exp (r*|coord z|) ∂W.two) ≤ (n:ℝ)^3 ∧
    Var[coord; W.two] = v+2*p ∧ (∫ z, (z 0 + z 1)^2 ∂W.two) = 2*v+2*p ∧
    v ≤ C/n ∧ v+2*p ≤ C*n*log n^3

theorem main_of_finite {C : ℝ} {N : ℕ} (hc : 1 ≤ C) (h : finiteFamily C N) :
    MainStatement := by
  apply main_of_moments (N := N) hc
  intro n hn
  obtain ⟨W,B,r,v,p,hz,h2,hb,hb',hs,hr,hi,he,hv,hp,hc',ht⟩ := h n hn
  refine ⟨W.output,B,r,v,p,inferInstance,W.admissible hz h2,W.symmetric,
    hb,hb',hs,hr,?_,?_,?_,?_,hc',ht⟩
  · rw [← W.two_map 0] at hi
    have g := hi.comp_aemeasurable (adjacent_measurable 0).aemeasurable
    simpa [Function.comp_def,coord,adjacent] using g
  · rw [← W.two_map 0,integral_map (adjacent_measurable 0).aemeasurable
      (show Measurable (fun z : Fin 2 → ℝ => exp (r*|coord z|)) by unfold coord; fun_prop).aestronglyMeasurable] at he
    simpa [coord,adjacent] using he
  · rw [← W.two_map 0,variance_map (show Measurable coord from measurable_pi_apply _).aemeasurable
      (adjacent_measurable 0).aemeasurable,shift_coord] at hv
    exact hv
  · rw [← W.two_map 0,integral_map (adjacent_measurable 0).aemeasurable ((show Measurable (fun z : Fin 2 → ℝ => (z 0 + z 1)^2) by fun_prop).aestronglyMeasurable)] at hp
    simpa [adjacent,pairSq] using hp

#print axioms main_of_finite
end LongRunVariance.Windows
