import Extraction.TailSets

noncomputable section
namespace Extraction
open MeasureTheory Finset
open scoped Classical
variable {k l u : ℕ}

def fixedBlock (k l u : ℕ) : Fin k → Fin (tailSize k l u) :=
  Fin.succ ∘ Fin.succ ∘ Fin.castAdd (l+u)

def lowerBlock (k l u : ℕ) : Fin l → Fin (tailSize k l u) :=
  Fin.succ ∘ Fin.succ ∘ Fin.natAdd k ∘ Fin.castAdd u

def upperBlock (k l u : ℕ) : Fin u → Fin (tailSize k l u) :=
  Fin.succ ∘ Fin.succ ∘ Fin.natAdd k ∘ Fin.natAdd l

def lowTerm (w : ℝ → ℝ) (c : ℝ) (a : Tuple k) (x : ℝ)
    (s : MonomialIndex (tailSize k l u)) :=
  (lowerSet l a x).indicator (fun z =>
    (c * parityFactor s * powerWeight w s 0 x * block w s (fixedBlock k l u) a) *
      block w s (lowerBlock k l u) z)

def highTerm (w : ℝ → ℝ) (y : ℝ) (s : MonomialIndex (tailSize k l u)) :=
  (upperSet u y).indicator (fun z =>
    powerWeight w s (Fin.succ 0) y * block w s (upperBlock k l u) z)

lemma terms_integrable (w : ℝ → ℝ) (c : ℝ) (a : Tuple k) (x y : ℝ)
    (s : MonomialIndex (tailSize k l u))
    (moment : ∀ i ≤ 2*(tailSize k l u-1), Integrable (fun z : ℝ => z^i * w z)) :
    Integrable (fun z : Tuple l × Tuple u => lowTerm w c a x s z.1 * highTerm w y s z.2)
      (volume.prod volume) := by
  apply Integrable.mul_prod
  · exact ((block_int w s moment _).const_mul _).indicator (lower_open l a x).measurableSet
  · exact ((block_int w s moment _).const_mul _).indicator (upper_open u y).measurableSet

lemma tail_expansion (w : ℝ → ℝ) (c : ℝ) (a : Tuple k) (x y : ℝ) (z : Tuple l × Tuple u) :
    tailModel w c a x y z =
      ∑ s : MonomialIndex (tailSize k l u), lowTerm w c a x s z.1 * highTerm w y s z.2 := by
  unfold tailModel lowTerm highTerm
  by_cases b : z.1 ∈ lowerSet l a x
  · by_cases d : z.2 ∈ upperSet u y
    · simp only [b,d,and_self,if_true,Set.indicator_of_mem,density_expansion,mul_sum]
      apply sum_congr rfl
      intro s _
      have e : (∏ i, powerWeight w s i (tailTuple a x y z i)) =
          block w s id (tailTuple a x y z) := rfl
      rw [e,tailTuple,block_cons,block_cons,block_append,block_append]
      simp only [fixedBlock,lowerBlock,upperBlock,Function.comp_def,id_eq]
      ring
    · simp [d]
  · simp [b]

#print axioms terms_integrable
#print axioms tail_expansion
end Extraction
