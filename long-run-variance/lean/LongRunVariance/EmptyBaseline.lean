import LongRunVariance.Empty
import LongRunVariance.OneEdge

noncomputable section
namespace LongRunVariance.Symbol
open Real Finset
variable {n : ℕ}

def comparison (η T N L : ℝ) (s : Fin (n+1) → ℤ) :=
  baseline η (halfBroad T) (halfEdge N L) s

theorem comparison_sum {η T N : ℝ} (he : 0 < η) (hu : η < 1) (ht : 1 ≤ T)
    (hp : 0 ≤ N) (L : ℝ) (s : Fin (n+1) → ℤ) :
    ∃ a : ℝ, HasSum (comparison η T N L s) a ∧ 0 < a ∧
      (∀ y, 0 < comparison η T N L s y) ∧ ∑ i, comparison η T N L s (singletonLabel i) ≤ a := by
  have pos := baseline_pos he hu (halfBroad_pos ht) (show ∀ i, 0 < halfEdge N L i from
    fun _ => exp_pos _) s
  have h := (baseline_sum he hu (halfBroad_pos ht) (fun i => (posEdge i))
    (halfBroad_sum ht) (halfEdge_le hp L) s).hasSum
  have a := all_singletons h pos
  exact ⟨_,h,a.1,pos,a.2⟩
where
  posEdge (i : ℤ) : 0 < halfEdge N L i := exp_pos _

theorem empty_baseline {N L R T τ C η a K : ℝ} (s : Fin (n+1) → ℤ)
    (hp : 1 ≤ N) (hr : 0 < R) (hu : 0 ≤ C) (ht : 1 ≤ T)
    (hT : T = 100000*R*N) (hl : L^2 = (n+1:ℝ)*T^2)
    (ha : τ = 1/(100*R)) (he : N = log (n+1:ℝ)) (hη : η = 1/((n+1:ℝ)*T^2))
    (hh : η < 1) (small : 4*C*T^3 ≤ smallC*R^8)
    (good : ∀ i, |suffixScore N L (observed s) i| ≤ 2*τ)
    (total : ∑ i, comparison η T N L s (singletonLabel i) ≤ a)
    (bound : -(C/R^8*exp (-|(ending s:ℝ)/2|/(4*R))) ≤ K) :
    -(a/4) ≤ startWeight η N L s*K := by
  have tp : 0 < T := by linarith
  have ep : 0 < η := by rw [hη]; positivity
  have hm : 0 ≤ startWeight η N L s :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hh.le) _) (prod_nonneg fun _ _ => (exp_pos _).le)
  exact empty_loss _ _ hp hr hm smallC_pos.le hu hT hl ha he hη small good _
    (singleton_lower ep hh ht N L s) total bound

#print axioms comparison_sum
#print axioms empty_baseline
end LongRunVariance.Symbol
