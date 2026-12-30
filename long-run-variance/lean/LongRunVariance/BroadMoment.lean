import LongRunVariance.BroadLaw

noncomputable section
namespace LongRunVariance.Symbol
open Real MeasureTheory Filter

def tailC := upper/lower
lemma tailC_pos : 0 < tailC := div_pos upper_pos lower_pos

lemma Z_pos {T : ℝ} (ht : 1 ≤ T) : 0 < Z T :=
  lt_of_lt_of_le (mul_pos (by linarith : 0 < T) lower_pos) (normalizer_lower ht)

lemma broad_tail {T : ℝ} (ht : 1 ≤ T) (i : ℤ) :
    |broad T i| ≤ tailC/T * exp (-|step i|/T) := by
  have tp : 0 < T := by linarith
  rw [broad,abs_div,abs_of_pos (Z_pos ht)]
  calc
    _ ≤ (upper * exp (-|step i|/T))/(T*lower) :=
      div_le_div₀ (mul_nonneg upper_pos.le (exp_pos _).le) (raw_tail tp i)
        (mul_pos tp lower_pos) (normalizer_lower ht)
    _ = _ := by unfold tailC; ring

lemma broad_symm (T : ℝ) (i : ℤ) : broad T (-i-1) = broad T i := by
  rw [broad,broad,raw_even]

lemma broad_mass {T : ℝ} (ht : 1 ≤ T) : HasSum (broad T) 1 := by
  have g := (raw_sum (by linarith : 0 < T)).div_const (Z T)
  rw [div_self (Z_pos ht).ne'] at g
  exact g

lemma sq_scaled {T : ℝ} (ht : 0 < T) (x : ℝ) :
    x^2 ≤ 16*T^2*exp (1/(2*T)*|x|) := by
  have h : |x|/(4*T) ≤ exp (|x|/(4*T)) := by linarith [add_one_le_exp (|x|/(4*T))]
  have g := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow,sq_abs,sq (exp _),← exp_add,
    show |x|/(4*T)+|x|/(4*T) = 1/(2*T)*|x| by ring] at g
  have l := (div_le_iff₀ (by positivity : 0 < (4*T)^2)).mp g
  exact l.trans_eq (by ring)

theorem broad_second {T : ℝ} (ht : 1 ≤ T) :
    ∃ u ≤ 96*tailC*T^2, HasSum (fun i => broad T i * step i ^ 2) u := by
  have tp : 0 < T := by linarith
  have cp := tailC_pos
  obtain ⟨a,ha,ea⟩ := step_exp tp (div_nonneg cp.le tp.le) le_rfl (broad_symm T) (broad_tail ht)
  have f : a ≤ 6*tailC := by
    apply ha.trans
    field_simp
    linarith
  unfold ExpBound at ea
  have h := ea.mul_left (16*T^2)
  have bp (i) : 0 ≤ broad T i := div_nonneg (smooth_pos _).le (Z_pos ht).le
  have le (i) : broad T i * step i ^ 2 ≤ 16*T^2 * (|broad T i| * exp (1/(2*T)*|step i|)) := by
    rw [abs_of_nonneg (bp i)]
    exact (mul_le_mul_of_nonneg_left (sq_scaled tp _) (bp i)).trans_eq (by ring)
  have s := Summable.of_nonneg_of_le (fun i => mul_nonneg (bp i) (sq_nonneg _)) le h.summable
  refine ⟨_,(s.tsum_le_tsum le h.summable).trans (h.tsum_eq.trans_le ?_),s.hasSum⟩
  exact (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 16*T^2)).trans_eq (by ring)

#print axioms broad_mass
#print axioms broad_second
end LongRunVariance.Symbol
