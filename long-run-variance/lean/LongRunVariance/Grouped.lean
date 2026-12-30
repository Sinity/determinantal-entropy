import LongRunVariance.Kernel
import LongRunVariance.EmptyBaseline
import LongRunVariance.EdgeLaw

noncomputable section
namespace LongRunVariance.Symbol
open Real Finset
variable {n : ℕ}

def PartitionData (A : ℤ → ℝ) (T N L η τ : ℝ) (s : Fin (n+1) → ℤ) (good : Label n → Prop) (bound : Prop) : Prop :=
  let W := comparison η T N L s
  let g := actualWeight η A (broad T) (rawEdge N L) s
  let E := emptyWeight η A (broad T) (rawEdge N L) s
  ∃ (G : Set (Label n)) (X : Type) (loss : X → ℝ) (e : ℝ),
    (∀ y : G, good y) ∧
    Charged (n+1) W (fun y : ↥(Gᶜ) => W y) ∧
    ((∑' y : ↥(Gᶜ), g y) + E = e + ∑' x, loss x) ∧
    Charged (n+1) W loss ∧
    (e = 0 ∨ (e = E ∧ (∀ i, |suffixScore N L (observed s) i| ≤ 2*τ) ∧
      bound))

def Grouping (A : ℤ → ℝ) (T N L η τ : ℝ) (s : Fin (n+1) → ℤ) (bound : Prop) : Prop :=
  let W := comparison η T N L s
  let g := actualWeight η A (broad T) (rawEdge N L) s
  PartitionData A T N L η τ s
    (fun y => ∃ (m : ℕ) (f : Fin m → ℝ), (∑ j, |f j-1|) ≤ 1/2 ∧ g y = W y * ∏ j, f j) bound

def Grouped (A : ℤ → ℝ) (C R T N L η τ : ℝ) (s : Fin (n+1) → ℤ) : Prop :=
  Grouping A T N L η τ s (
      -(C/R^8*exp (-|(ending s:ℝ)/2|/(4*R))) ≤ emptyKernel A N L s)

lemma rawEdge_sum {N L : ℝ} (hn : 1 ≤ N) (hl : 0 < L) : Summable (rawEdge N L) := by
  obtain ⟨c,hc,h⟩ := edge_normalizer hl hn
  refine (h.summable.mul_left c⁻¹).congr fun i => ?_
  rw [rawEdge,← mul_div_assoc,inv_mul_cancel₀ hc.ne']

theorem path_of_grouped {A : ℤ → ℝ} {C R T N L η τ : ℝ} (s : Fin (n+1) → ℤ)
    (ma : Summable A) (hn : 2 ≤ n+1) (hp : 1 ≤ N) (hr : 0 < R) (hu : 0 ≤ C)
    (ht : 1 ≤ T) (hT : T = 100000*R*N) (hl : L^2 = (n+1:ℝ)*T^2) (lp : 0 < L)
    (ha : τ = 1/(100*R)) (he : N = log (n+1:ℝ)) (hη : η = 1/((n+1:ℝ)*T^2))
    (small : 4*C*T^3 ≤ smallC*R^8) (h : Grouped A C R T N L η τ s) :
    0 < pathMass (mix η A (broad T)) (rawEdge N L) s := by
  have tp : 0 < T := by linarith
  have ep : 0 < η := by rw [hη]; positivity
  have hh : η < 1 := by
    have a : 2 ≤ (n+1:ℝ) := by exact_mod_cast hn
    rw [hη,div_lt_one (by positivity)]
    exact (by linarith : 1 < (n+1:ℝ)).trans_le
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht))
  obtain ⟨a,hw,hz,pos,total⟩ := comparison_sum ep hh ht (by linarith : 0 ≤ N) L s
  obtain ⟨G,X,loss,e,test,bad,cut,hx,empty⟩ := h
  refine partition_positive ma (broad_mass ht).summable (rawEdge_sum hp lp) s hn hw
    (fun i => (pos i).le) hz G test bad cut ?_ hx
  rcases empty with rfl|⟨rfl,good,bound⟩
  · linarith
  · rw [empty_identity]
    exact empty_baseline s hp hr hu ht hT hl ha he hη hh small good total bound

#print axioms path_of_grouped
end LongRunVariance.Symbol
