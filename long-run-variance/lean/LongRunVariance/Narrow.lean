import LongRunVariance.EvenConstruction
import LongRunVariance.BroadMoment

noncomputable section
namespace LongRunVariance.Symbol
open Real Filter

lemma path_rescale {n : ℕ} (q p : ℤ → ℝ) (s : Fin (n+1) → ℤ) (c : ℝ) :
    pathMass q (fun i => c * p i) s = c^n * pathMass q p s := by
  rw [pathMass,pathMass,← tsum_mul_left]
  apply tsum_congr
  intro v
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

/-- Only the narrow signed mass and the path inequality remain. The
broad normalized integral and hyperbolic-cosine edge are fixed. -/
def NarrowInput (C K : ℝ) (t : ℕ) : Prop :=
  let T := broadScale K t
  ∃ (A : ℤ → ℝ) (v : ℝ),
    HasSum A 1 ∧ (∀ i, A (-i-1) = A i) ∧ HasSum (fun i => A i * step i ^ 2) v ∧
    v ≤ C/t ∧ (∀ i, |A i| ≤ C * exp (-|step i|/T)) ∧
    ∀ s : Fin ((t-1)+1) → ℤ,
      0 ≤ pathMass (mix (1/(t*T^2)) A (broad T)) (edgeWeight K t 1) s

theorem of_narrow {C K : ℝ} (hk : 1 ≤ K)
    (h : ∀ᶠ t : ℕ in atTop, Even t → NarrowInput C K t) : MainStatement := by
  let D := max (max 1 C) (max (K^2) (96*tailC))
  have a : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have b : C ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have d : K^2 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have f : 96*tailC ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  apply of_even_construction a hk d
  filter_upwards [h,scales a hk d] with t ht hs
  intro even
  obtain ⟨A,v,ma,sa,va,hv,ta,hm⟩ := ht even
  let T := broadScale K t
  have tp : 1 ≤ T := hs.2.2.2.2.1
  obtain ⟨u,hu,mu⟩ := broad_second tp
  refine ⟨A,broad T,v,u,ma,broad_mass tp,sa,broad_symm T,va,mu,
    hv.trans (div_le_div_of_nonneg_right b (Nat.cast_nonneg _)),
    hu.trans (mul_le_mul_of_nonneg_right f (sq_nonneg _)),?_,?_,?_⟩
  · intro i
    exact (ta i).trans (mul_le_mul_of_nonneg_right b (exp_pos _).le)
  · intro i
    apply (broad_tail tp i).trans
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact (div_le_self tailC_pos.le tp).trans (by linarith [tailC_pos])

  · intro c hc s
    have e : edgeWeight K t c = fun i => c * edgeWeight K t 1 i := by
      funext i
      rw [edgeWeight,edgeWeight,← mul_div_assoc,mul_one]
    rw [e,path_rescale]
    exact mul_nonneg (pow_nonneg hc.le _) (hm s)

#print axioms of_narrow
end LongRunVariance.Symbol
