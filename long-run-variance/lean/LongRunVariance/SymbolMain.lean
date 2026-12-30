import LongRunVariance.GroupedMain
import LongRunVariance.FixedSymbol
import LongRunVariance.FixedRate

noncomputable section
namespace LongRunVariance.Symbol
open Real Filter Propagation

def SymbolInput (C B D : ℝ) (t : ℕ) : Prop :=
  let N := log t
  let R := 100*N
  let T := 100000*R*N
  let L := √(t:ℝ)*T
  ∃ (A : ℤ → ℝ) (v : ℝ),
    HasSum A 1 ∧ (∀ i, A (-i-1) = A i) ∧ HasSum (fun i => A i * step i ^ 2) v ∧
    v ≤ C/t ∧ (∀ i, |A i| ≤ C * exp (-|step i|/T)) ∧
    Strip (onOdd A) R (exp (D/t)) ∧ StableAt t (onOdd A) R (B/R^8) ∧
    ∀ s : Fin ((t-1)+1) → ℤ, Grouping A T N L (1/(t*T^2)) (1/(100*R)) s True

theorem of_symbol {C B D : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B)
    (h : ∀ᶠ t : ℕ in atTop, Even t → SymbolInput C B D t) : MainStatement := by
  let U := B+2*exp D+62208000*exp D
  apply of_grouped (C := max C U) (le_max_of_le_left hc)
  filter_upwards [h,fixed_rate D,eventually_ge_atTop (100:ℕ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with t g rate ht hn
  intro even
  change 1 ≤ log t at hn
  have hn' : 0 < log t := by linarith
  have hp : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have e : t-1+1 = t := by omega
  have count : ((t-1:ℕ):ℝ)+1 = (t:ℝ) := by exact_mod_cast e
  obtain ⟨A,v,ma,sa,va,hv,ta,strip,stable,groups⟩ := g even
  refine ⟨A,v,ma,sa,va,hv.trans (div_le_div_of_nonneg_right (le_max_left _ _) hp.le),
    fun i => (ta i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le),?_⟩
  intro s
  obtain ⟨G,X,loss,w,test,bad,cut,hx,empty⟩ := groups s
  refine ⟨G,X,loss,w,test,bad,cut,hx,?_⟩
  rcases empty with hw|⟨hw,good,_⟩
  · exact Or.inl hw
  refine Or.inr ⟨hw,good,?_⟩
  let R := 100*log t
  let T := 100000*R*log t
  have r := fixed_symbol (N := log t) (R := R) (T := T) (L := √(t:ℝ)*T)
    (D := D) (E := 62208000*exp D) (A := A) s
    (by rw [count]; exact_mod_cast ht) hn (by rw [count]) rfl rfl
    (by rw [mul_pow,sq_sqrt hp.le,count]) (by unfold T R; positivity) hb
    (by rw [count]; exact strip) (by rw [e]; exact stable)
    (by rw [e,count]; exact rate) good
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_right C U) (by positivity)) (exp_pos _).le)) r

#print axioms of_symbol
end LongRunVariance.Symbol
