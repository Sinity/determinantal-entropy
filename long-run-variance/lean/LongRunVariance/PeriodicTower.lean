import LongRunVariance.WaveJet
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Function

def towerLine (f : ℝ → ℂ) (i : ℕ) (x : ℝ) :=
  (↑(4*π:ℝ):ℂ)^i * iteratedDeriv i f (4*π*x)

lemma tower_period {f : ℝ → ℂ} (h : Periodic f (2*π)) (i : ℕ) :
    Periodic (towerLine f i) 1 := by
  have g : Periodic (iteratedDeriv i f) (2*π) := by
    induction i with
    | zero => rwa [iteratedDeriv_zero]
    | succ i ih =>
      rw [iteratedDeriv_succ]
      intro x
      have e : (fun y => iteratedDeriv i f (y+2*π)) = iteratedDeriv i f := funext ih
      rw [← deriv_comp_add_const,e]
  intro x
  rw [towerLine,towerLine,show 4*π*(x+1) = 4*π*x+2*π+2*π by ring,g,g]

lemma tower_deriv {f : ℝ → ℂ} (h : ContDiff ℝ 42 f) {i : ℕ} (hi : i < 42) (x : ℝ) :
    HasDerivAt (towerLine f i) (towerLine f (i+1) x) x := by
  have d := ((contDiff_nat_iff_iteratedDeriv (n := 42)).mp h).2 i hi
  have g := (d (4*π*x)).hasDerivAt.scomp (h := fun y : ℝ => 4*π*y) x
    ((hasDerivAt_id' x).const_mul (4*π))
  have b := g.const_mul ((↑(4*π:ℝ):ℂ)^i)
  rw [mul_one,Complex.real_smul,← iteratedDeriv_succ,← mul_assoc,← pow_succ] at b
  exact b

lemma circle_lift {f : ℝ → ℂ} (h : Periodic f 1) (c : Continuous f) :
    ∃ F : Wave, liftWave F = f := by
  exact ⟨⟨AddCircle.liftIco 1 0 f,AddCircle.liftIco_continuous (h 0).symm c.continuousOn⟩,
    funext (AddCircle.liftIco_coe_apply_of_periodic h 0)⟩

lemma tower_wave {f : ℝ → ℂ} (h : ContDiff ℝ 42 f) (p : Periodic f (2*π)) :
    ∃ u : ℕ → Wave, ∀ i ≤ 42, liftWave (u i) = towerLine f i := by
  have g (i : ℕ) : ∃ F : Wave, i ≤ 42 → liftWave F = towerLine f i := by
    by_cases hi : i ≤ 42
    · have c := ((contDiff_nat_iff_iteratedDeriv (n := 42)).mp h).1 i hi
      obtain ⟨F,e⟩ := circle_lift (tower_period p i)
        (continuous_const.mul (c.comp (by fun_prop : Continuous (fun x : ℝ => 4*π*x))))
      exact ⟨F,fun _ => e⟩
    · exact ⟨0,fun e => (hi e).elim⟩
  choose u hu using g
  exact ⟨u,hu⟩

#print axioms tower_wave
#print axioms tower_deriv
end
end LongRunVariance.Symbol.Propagation
