import Extraction.MomentMatrix

noncomputable section
namespace Extraction
open MeasureTheory Matrix Finset Equiv
variable {N : ℕ}

abbrev MonomialIndex (N : ℕ) := Perm (Fin N) × Perm (Fin N)

def parityFactor (s : MonomialIndex N) : ℝ :=
  ((Perm.sign s.1 : ℤ) : ℝ) * ((Perm.sign s.2 : ℤ) : ℝ)

def powerWeight (w : ℝ → ℝ) (s : MonomialIndex N) (i : Fin N) :=
  monomialPair w (s.1 i) (s.2 i)

theorem density_expansion (w : ℝ → ℝ) (v : Fin N → ℝ) :
    density w v = ∑ s : MonomialIndex N, parityFactor s * ∏ i, powerWeight w s i (v i) := by
  rw [density,← det_transpose,det_apply',sq,Fintype.sum_prod_type]
  simp only [sum_mul,mul_sum,transpose_apply,vandermonde_apply]
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro τ _
  simp only [parityFactor,powerWeight,monomialPair,prod_mul_distrib]
  ring

lemma density_perm (w : ℝ → ℝ) (v : Fin N → ℝ) (σ : Perm (Fin N)) :
    density w (v ∘ σ) = density w v := by
  have e : vandermonde (v ∘ σ) = (vandermonde v).submatrix σ id := by
    ext i j
    simp [vandermonde_apply]
  have p := Equiv.prod_comp σ (fun i => w (v i))
  rw [density,density,e,det_permute]
  simp only [Function.comp_apply] at *
  rw [p,mul_pow]
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [h]

#print axioms density_expansion
#print axioms density_perm
end Extraction
