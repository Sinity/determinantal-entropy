import LongRunVariance.LossGeometry

noncomputable section
namespace LongRunVariance.Symbol
open Real Filter Propagation

def SignedStepInput (C B D J : ℝ) (t : ℕ) :=
  ∃ A : ℤ → ℝ, StepConditions A C B D J (100*log t) (100000*(100*log t)*log t) t

def InsertionGeometry (t : ℕ) :=
  let N := log t
  let R := 100*N
  let T := 100000*R*N
  ∀ hr : 0 < R, ∀ s : Fin ((t-1)+1) → ℤ, Geometry hr T s N (√(t:ℝ)*T)

theorem of_geometry {C B D J : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B) (hd : 0 ≤ D) (hj : 0 ≤ J)
    (symbol : ∀ᶠ t : ℕ in atTop, Even t → SignedStepInput C B D J t)
    (geo : ∀ᶠ t : ℕ in atTop, Even t → InsertionGeometry t) : MainStatement := by
  apply of_actual hc hb hd hj
  filter_upwards [symbol,geo,eventual_insertion_price,fixed_rate D,price_eventual (exp D) J,
    eventually_ge_atTop (100:ℕ),(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max 1 (D+1/2)))] with t g geom price rate sm ht hn
  intro even
  change max 1 (D+1/2) ≤ log t at hn
  obtain ⟨hn,budget⟩ := max_le_iff.mp hn
  have hn' : 0 < log t := by linarith
  have hp : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  let R := 100*log t
  let T := 100000*R*log t
  let L := √(t:ℝ)*T
  let η := 1/((t:ℝ)*T^2)
  have rp : 0 < R := by unfold R; positivity
  have tp : 1 ≤ T := one_le_mul_of_one_le_of_one_le (by unfold R; linarith) hn
  have tpos : 0 < T := by linarith
  have lp : 0 < L := by unfold L; positivity
  have big : 100 ≤ (t:ℝ) := by exact_mod_cast ht
  have ne : ((t-1:ℕ):ℝ)+1 = (t:ℝ) := by exact_mod_cast (by omega : t-1+1=t)
  have eu : η < 1 := by
    unfold η
    rw [div_lt_one (by positivity)]
    exact (by linarith : 1 < (t:ℝ)).trans_le (le_mul_of_one_le_right hp.le (one_le_pow₀ tp))
  have small : log t/L ≤ 1/(100*R) := by
    rw [div_le_div_iff₀ lp (by positivity),one_mul]
    have a : 1 ≤ √(t:ℝ) := Real.one_le_sqrt.mpr (by linarith)
    exact (show log t*(100*R) ≤ T by unfold T; nlinarith).trans (le_mul_of_one_le_left tpos.le a)
  obtain ⟨A,h⟩ := g even
  refine ⟨A,h,?_⟩
  obtain ⟨ma,sa,_,_,strip,_,near⟩ := h
  have fam := test_family (t := t) (N := log t) (R := R) (T := T) (L := L)
    big hd hj hn rfl rfl rfl (by unfold L; rw [mul_pow,sq_sqrt hp.le]) lp rate sm strip near
  intro s
  refine bad_of_geometry rp hn lp small (div_nonneg hd hp.le) strip tp ?_ ma.summable sa
    (by positivity) eu (by omega) (by rw [ne]) rfl ?_ ?_ price (geom even rp s)
  · rwa [show t-1+1 = t by omega]
  · change 6*R ≤ 100000*R*log t; nlinarith
  · rw [ne,mul_div_cancel₀ _ hp.ne']
    exact budget

#print axioms of_geometry
end LongRunVariance.Symbol
