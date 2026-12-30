import LongRunVariance.Grouped
import LongRunVariance.Narrow

noncomputable section
namespace LongRunVariance.Symbol
open Real Filter

def GroupedInput (C : ℝ) (t : ℕ) : Prop :=
  let N := log t
  let R := 100*N
  let T := 100000*R*N
  let L := √(t:ℝ)*T
  ∃ (A : ℤ → ℝ) (v : ℝ),
    HasSum A 1 ∧ (∀ i, A (-i-1) = A i) ∧ HasSum (fun i => A i * step i ^ 2) v ∧
    v ≤ C/t ∧ (∀ i, |A i| ≤ C * exp (-|step i|/T)) ∧
    ∀ s : Fin ((t-1)+1) → ℤ, Grouped A C R T N L (1/(t*T^2)) (1/(100*R)) s

lemma budget_eventual (C : ℝ) :
    ∀ᶠ t : ℕ in atTop, 4*C*(100000*(100*log t)*log t)^3 ≤ smallC*(100*log t)^8 := by
  have hp := smallC_pos
  let D := 4*C*10000000^3/(smallC*100^8)
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (max 1 D))] with t h
  change max 1 D ≤ log t at h
  obtain ⟨hl,hd⟩ := max_le_iff.mp h
  have g : D ≤ log t^2 := hd.trans (by nlinarith)
  rw [show D = 4*C*10000000^3/(smallC*100^8) by rfl,div_le_iff₀ (by positivity)] at g
  linarith only [mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ log t^6)]

theorem of_grouped {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ t : ℕ in atTop, Even t → GroupedInput C t) : MainStatement := by
  apply of_narrow (C := C) (K := 10000000) (by norm_num)
  filter_upwards [h,budget_eventual C,eventually_ge_atTop (2:ℕ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with t g small ht hl
  intro even
  change 1 ≤ log t at hl
  have lp : 0 < log t := by linarith
  have hp : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have e : broadScale 10000000 t = 100000*(100*log t)*log t := by unfold broadScale; ring
  obtain ⟨A,v,ma,sa,va,hv,ta,groups⟩ := g even
  unfold NarrowInput
  dsimp only
  rw [e]
  refine ⟨A,v,ma,sa,va,hv,ta,?_⟩
  intro s
  have count : ((t-1:ℕ):ℝ)+1 = (t:ℝ) := by exact_mod_cast (by omega : t-1+1=t)
  have one : 1 ≤ 100000*(100*log t)*log t :=
    one_le_mul_of_one_le_of_one_le (by linarith) hl
  have r := path_of_grouped (L := √(t:ℝ)*(100000*(100*log t)*log t)) (R := 100*log t) s ma.summable (by omega) hl (by positivity) hc one rfl
    (by rw [count,mul_pow,Real.sq_sqrt hp.le]) (by positivity) rfl (by rw [count])
    (by rw [count]) small (groups s)
  unfold edgeWeight edgeScale
  rw [e]
  exact r.le

#print axioms of_grouped
end LongRunVariance.Symbol
