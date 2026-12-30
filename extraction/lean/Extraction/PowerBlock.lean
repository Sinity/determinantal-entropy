import Extraction.DensityExpansion

noncomputable section
namespace Extraction
open MeasureTheory Finset
variable {N k l : ℕ}

def block (w : ℝ → ℝ) (s : MonomialIndex N) (e : Fin k → Fin N) (v : Fin k → ℝ) :=
  ∏ i, powerWeight w s (e i) (v i)

lemma block_int (w : ℝ → ℝ) (s : MonomialIndex N)
    (moment : ∀ i ≤ 2*(N-1), Integrable (fun z : ℝ => z^i * w z))
    (e : Fin k → Fin N) :
    Integrable (block w s e) := by
  exact Integrable.fintype_prod (μ := fun _ => volume)
    (f := fun i => powerWeight w s (e i)) fun i => pair_int w moment _ _

lemma block_append (w : ℝ → ℝ) (s : MonomialIndex N) (e : Fin (k+l) → Fin N)
    (u : Fin k → ℝ) (v : Fin l → ℝ) :
    block w s e (Fin.append u v) =
      block w s (e ∘ Fin.castAdd l) u * block w s (e ∘ Fin.natAdd k) v := by
  simp [block,Fin.prod_univ_add]

lemma block_cons (w : ℝ → ℝ) (s : MonomialIndex N) (e : Fin (k+1) → Fin N)
    (x : ℝ) (v : Fin k → ℝ) :
    block w s e (Fin.cons x v) =
      powerWeight w s (e 0) x * block w s (e ∘ Fin.succ) v := by
  simp [block,Fin.prod_univ_succ]

#print axioms block_int
end Extraction
