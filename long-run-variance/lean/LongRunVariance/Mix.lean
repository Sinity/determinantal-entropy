import LongRunVariance.SymmetricStep
import LongRunVariance.SiteBounds

noncomputable section
namespace LongRunVariance.Symbol
open Real

def mix (η : ℝ) (A b : ℤ → ℝ) (i : ℤ) := (1-η)*A i + η*b i

variable {η v u r a d : ℝ} {A b : ℤ → ℝ}

/-- The signed narrow component and the broad probability component have
the same reflection about the origin on the half-integer lattice. -/
theorem mixture (m : HasSum A 1) (p : HasSum b 1)
    (am : HasSum (fun i => A i * step i ^ 2) v)
    (bm : HasSum (fun i => b i * step i ^ 2) u)
    (ha : ∀ i, A (-i-1) = A i) (hb : ∀ i, b (-i-1) = b i) :
    EvenMass (mix η A b) step ((1-η)*v+η*u) := by
  refine ⟨?_,?_,⟨fun i => -i-1,fun i => -i-1,fun i => by dsimp; omega,
    fun i => by dsimp; omega⟩,?_⟩
  · have g := (m.mul_left (1-η)).add (p.mul_left η)
    unfold mix
    simpa only [mul_one,sub_add_cancel] using g
  · have g := (am.mul_left (1-η)).add (bm.mul_left η)
    simpa only [mix,add_mul,mul_assoc] using g
  · intro i
    change mix η A b (-i-1) = mix η A b i ∧ step (-i-1) = -step i
    simp [mix,ha,hb,step]
    <;> ring

lemma mix_exp (hl : 0 ≤ η) (hu : η ≤ 1) (h : ExpBound A step r a) (g : ExpBound b step r d) :
    ∃ c ≤ (1-η)*a + η*d, ExpBound (mix η A b) step r c := by
  unfold ExpBound at h g
  have H := (h.mul_left (1-η)).add (g.mul_left η)
  let f (i : ℤ) := |mix η A b i| * exp (r*|step i|)
  have nonneg (i) : 0 ≤ f i := mul_nonneg (abs_nonneg _) (exp_pos _).le
  have bound (i : ℤ) : f i ≤ (1-η)*(|A i| * exp (r*|step i|)) + η*(|b i| * exp (r*|step i|)) := by
    rw [← mul_assoc,← mul_assoc,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    unfold mix
    exact (abs_add_le ((1-η)*A i) (η*b i)).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_nonneg (sub_nonneg.mpr hu)])
  have s := Summable.of_nonneg_of_le nonneg bound H.summable
  exact ⟨_,(s.tsum_le_tsum bound H.summable).trans_eq H.tsum_eq,s.hasSum⟩

lemma mix_second {C n T : ℝ} (hn : 0 < n) (ht : 0 < T) (hu : 1/(n*T^2) ≤ 1)
    (hc : 0 ≤ C) (hv : v ≤ C/n) (hb : u ≤ C*T^2) :
    (1-1/(n*T^2))*v + 1/(n*T^2)*u ≤ 2*C/n := by
  have l := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hu)
  have f := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1/(n*T^2))
  rw [show 1/(n*T^2)*(C*T^2) = C/n by field_simp] at f
  have z : 0 ≤ 1/(n*T^2)*(C/n) := by positivity
  rw [sub_mul,one_mul] at l
  rw [mul_div_assoc]
  linarith

#print axioms mixture
#print axioms mix_exp
#print axioms mix_second
end LongRunVariance.Symbol
