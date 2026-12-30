import LongRunVariance.GoodRecord
import LongRunVariance.SplitMain

noncomputable section
namespace LongRunVariance.Symbol
open Real Filter Propagation

def StepConditions (A : ℤ → ℝ) (C B D J R T : ℝ) (t : ℕ) :=
  HasSum A 1 ∧ (∀ i, A (-i-1) = A i) ∧
  (∃ v : ℝ, HasSum (fun i => A i * step i ^ 2) v ∧ v ≤ C/t) ∧
  (∀ i, |A i| ≤ C * exp (-|step i|/T)) ∧ Strip (onOdd A) R (exp (D/t)) ∧
  IntegerStable t A R (B/R^8) ∧ NearZero (onOdd A) R (J/((t:ℝ)*R^2))

def BadRecords {n : ℕ} (A : ℤ → ℝ) (η τ T N L : ℝ) (s : Fin (n+1) → ℤ) :=
  PartitionData A T N L η τ s (GoodRecord τ N L s) True

def GoodInput (C B D J : ℝ) (t : ℕ) : Prop :=
  let N := log t
  let R := 100*N
  let T := 100000*R*N
  let L := √(t:ℝ)*T
  ∃ A : ℤ → ℝ, StepConditions A C B D J R T t ∧
    ∀ s : Fin ((t-1)+1) → ℤ, BadRecords A (1/((t:ℝ)*T^2)) (1/(100*R)) T N L s

theorem of_good {C B D J : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B) (hd : 0 ≤ D) (hj : 0 ≤ J)
    (h : ∀ᶠ t : ℕ in atTop, Even t → GoodInput C B D J t) : MainStatement := by
  apply of_split hc hb hd hj
  filter_upwards [h,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with t g hn
  intro even
  change 1 ≤ log t at hn
  have rp : 0 < 100*log t := by linarith
  have tp : 1 ≤ 100000*(100*log t)*log t := one_le_mul_of_one_le_of_one_le (by linarith) hn
  obtain ⟨A,⟨ma,sa,⟨v,va,hv⟩,ta,strip,stable,near⟩,bad⟩ := g even
  refine ⟨A,v,ma,sa,va,hv,ta,strip,stable,near,?_⟩
  intro s
  obtain ⟨G,X,loss,w,test,base,cut,hx,empty⟩ := bad s
  exact ⟨G,X,loss,w,fun y => split_good_record rp tp sa _ s y.val (test y),base,cut,hx,empty⟩

#print axioms of_good
end LongRunVariance.Symbol
