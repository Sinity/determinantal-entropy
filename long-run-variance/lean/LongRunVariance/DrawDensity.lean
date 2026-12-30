import LongRunVariance.DrawPair
import LongRunVariance.Convolution

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
variable {a : ℝ}

def densityWave (a : ℝ) : Wave := series (fun j => (atomWeight a j:ℂ))

lemma density_sum (a : ℝ) : Summable (fun j => (atomWeight a j:ℂ)) :=
  Complex.summable_ofReal.mpr (atom_sum a)

lemma density_double {a : ℝ} (ha : 0 < a) (x : Torus) :
    densityWave a (x+x) = (atomMass a:ℂ)*targetWave a x := by
  rw [densityWave,eval_series (density_sum a),← (target_eval ha x).tsum_eq,← tsum_mul_left]
  apply tsum_congr
  intro j
  have e : AddCircle.fourier j (x+x) = AddCircle.fourier (2*j) x := by
    rw [two_mul,AddCircle.fourier_add,character_sum]
  have g : (atomMass a:ℂ) ≠ 0 := by exact_mod_cast (atom_mass_pos ha).ne'
  rw [e,targetWeight,Complex.ofReal_div,← mul_assoc,mul_div_cancel₀ _ g]

lemma density_character (ha : 0 < a) (j : ℤ) :
    (drawPair ha ^ 24) (AddCircle.fourier j) 0 =
      coeff 0 (AddCircle.fourier j * densityWave a) := by
  rw [repeat_character,coeff_shift,densityWave,coeff_series (density_sum a),zero_sub]
  simp [atomWeight,atom_neg]

theorem density_identity (ha : 0 < a) (f : Wave) :
    (drawPair ha ^ 24) f 0 = coeff 0 (f*densityWave a) := by
  let M : Submodule ℂ Wave :=
    { carrier := {g | (drawPair ha ^ 24) g 0 = coeff 0 (g*densityWave a)}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_setOf_eq] at hx hy ⊢
        rw [map_add,ContinuousMap.add_apply,hx,hy,add_mul,map_add]
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_setOf_eq] at hx ⊢
        rw [map_smul,ContinuousMap.smul_apply,hx,smul_mul_assoc,map_smul] }
  have closed : IsClosed (M : Set Wave) := isClosed_eq
    (show Continuous (fun g : Wave => (drawPair ha ^ 24) g 0) by fun_prop)
    (show Continuous (fun g : Wave => coeff 0 (g*densityWave a)) by fun_prop)
  have incl : Submodule.span ℂ (Set.range (@AddCircle.fourier (1:ℝ))) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact density_character ha j
  have total := Submodule.topologicalClosure_minimal _ incl closed
  rw [AddCircle.span_fourier_closure_eq_top] at total
  exact total (show f ∈ (⊤ : Submodule ℂ Wave) by simp)

#print axioms density_double
#print axioms density_identity
end
end LongRunVariance.Symbol.Propagation
