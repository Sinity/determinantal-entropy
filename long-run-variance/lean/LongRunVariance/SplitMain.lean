import LongRunVariance.SymbolMain
import LongRunVariance.RecordProduct
import LongRunVariance.EvenCoefficient

noncomputable section
namespace LongRunVariance.Symbol
open Real Filter Propagation

def SplitInput (C B D J : ℝ) (t : ℕ) : Prop :=
  let N := log t
  let R := 100*N
  let T := 100000*R*N
  let L := √(t:ℝ)*T
  let η := 1/((t:ℝ)*T^2)
  ∃ (A : ℤ → ℝ) (v : ℝ),
    HasSum A 1 ∧ (∀ i, A (-i-1) = A i) ∧ HasSum (fun i => A i * step i ^ 2) v ∧
    v ≤ C/t ∧ (∀ i, |A i| ≤ C * exp (-|step i|/T)) ∧
    Strip (onOdd A) R (exp (D/t)) ∧ IntegerStable t A R (B/R^8) ∧
    NearZero (onOdd A) R (J/((t:ℝ)*R^2)) ∧
    ∀ s : Fin ((t-1)+1) → ℤ, PartitionData A T N L η (1/(100*R)) s
      (SplitRecord R η T N L A s) True

theorem of_split {C B D J : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B) (hd : 0 ≤ D) (hj : 0 ≤ J)
    (h : ∀ᶠ t : ℕ in atTop, Even t → SplitInput C B D J t) : MainStatement := by
  apply of_symbol (D := D) hc hb
  filter_upwards [h,fixed_rate D,price_eventual (exp D) J,eventually_ge_atTop (100:ℕ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with t g rate sm ht hn
  intro even
  change 1 ≤ log t at hn
  have hn' : 0 < log t := by linarith
  have hp : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  let R := 100*log t
  let T := 100000*R*log t
  have rp : 0 < R := by unfold R; positivity
  have tp : 1 ≤ T := one_le_mul_of_one_le_of_one_le (by unfold R; linarith) hn
  have tpos : 0 < T := by linarith
  obtain ⟨A,v,ma,sa,va,hv,ta,strip,stable,near,groups⟩ := g even
  refine ⟨A,v,ma,sa,va,hv,ta,strip,stable_of_integer even (by positivity) strip stable,?_⟩
  have fam := test_family (t := t) (N := log t) (R := R) (T := T) (L := √(t:ℝ)*T)
    (by exact_mod_cast ht) hd hj hn rfl rfl rfl (by rw [mul_pow,sq_sqrt hp.le])
    (by positivity) rate sm strip near
  intro s
  obtain ⟨G,X,loss,w,test,bad,cut,hx,empty⟩ := groups s
  refine ⟨G,X,loss,w,?_,bad,cut,hx,empty⟩
  intro y
  have p := record_product rp hn'.le strip tp s y.val (test y)
  have e : t-1+1 = t := by omega
  rw [e] at p
  exact product_good fam p

#print axioms of_split
end LongRunVariance.Symbol
