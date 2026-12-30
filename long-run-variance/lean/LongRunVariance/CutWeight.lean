import LongRunVariance.CutHeight
import LongRunVariance.PieceProduct

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset
variable {τ R N L : ℝ} {z : ℕ → Option ℝ} {m : ℕ} {u : ℤ} {ps : List Piece}

def walkWeight (A : ℤ → ℝ) (N L : ℝ) (z : ℕ → Option ℝ) (u : ℤ) (v : Fin m → ℤ) :=
  ∏ i : Fin m, A (v i)*exp (siteLog N L ((pathAt u v (i.val+1):ℝ)/2) (z i.val))

def readSegment (b : ∀ p ∈ ps, PieceControlled R (scoreAtLevel N L z) p) (i : Fin ps.length) :=
  segmentOf N L z (ps.get i) (b _ (List.get_mem ps i))

lemma walk_split (A : ℤ → ℝ) (h : Traversal τ (scoreAtLevel N L z) 0 m u ps)
    (b : ∀ p ∈ ps, PieceControlled R (scoreAtLevel N L z) p) (v : Fin m → ℤ)
    (f : ∀ p ∈ ps, follows (pathAt u v) p) :
    walkWeight A N L z u v =
      (∏ i, exp (readSegment b i).startLog) * ∏ i, (readSegment b i).term A (cutRead h v i) := by
  let e := Equiv.ofBijective _ (cut_bijective h)
  rw [walkWeight,← e.prod_comp,Fintype.prod_sigma,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [segment_weight]
  apply prod_congr rfl
  intro j _
  change A (v (cutSlot h ⟨i,j⟩))*exp
    (siteLog N L ((pathAt u v ((cutSlot h ⟨i,j⟩).val+1):ℝ)/2) (z (cutSlot h ⟨i,j⟩).val)) = _
  rw [cut_height h v f i j]
  rfl

open scoped Classical
theorem fiber_weight (A : ℤ → ℝ) (h : Traversal τ (scoreAtLevel N L z) 0 m u ps)
    (b : ∀ p ∈ ps, PieceControlled R (scoreAtLevel N L z) p) (v : Fin m → ℤ) :
    (if ∀ p ∈ ps, follows (pathAt u v) p then walkWeight A N L z u v else 0) =
      (∏ i, exp (readSegment b i).startLog) *
        ∏ i, pieceMass (readSegment b i) A (ps.get i).delta (cutRead h v i) := by
  split
  · rename_i f
    rw [walk_split A h b v f]
    simp only [pieceMass,(cut_fiber h v).mp f,ite_true]
  · rename_i f
    have e := mt (cut_fiber h v).mpr f
    push Not at e
    obtain ⟨i,hi⟩ := e
    symm
    apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_univ i)
    exact if_neg hi

#print axioms fiber_weight
end
end LongRunVariance.Symbol.Propagation
