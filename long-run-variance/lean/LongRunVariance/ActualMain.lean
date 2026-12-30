import LongRunVariance.BadBaseline
import LongRunVariance.GoodMain
import LongRunVariance.InsertionRate

noncomputable section
namespace LongRunVariance.Symbol
open Real Filter Propagation

def BadActual {n : ℕ} (A : ℤ → ℝ) (η R T N L : ℝ) (s : Fin (n+1) → ℤ) :=
  let G := controlledLabels R N L s
  let W := comparison η T N L s
  let g := actualWeight η A (broad T) (rawEdge N L) s
  let E := emptyWeight η A (broad T) (rawEdge N L) s
  ∃ (X : Type) (loss : X → ℝ) (e : ℝ),
    ((∑' y : ↥(Gᶜ), g y) + E = e + ∑' x, loss x) ∧ Charged (n+1) W loss ∧
    (e = 0 ∨ (e = E ∧ (∀ i, |suffixScore N L (observed s) i| ≤ 2*(1/(100*R)))))

def ActualInput (C B D J : ℝ) (t : ℕ) : Prop :=
  let N := log t
  let R := 100*N
  let T := 100000*R*N
  let L := √(t:ℝ)*T
  ∃ A : ℤ → ℝ, StepConditions A C B D J R T t ∧
    ∀ s : Fin ((t-1)+1) → ℤ, BadActual A (1/((t:ℝ)*T^2)) R T N L s

theorem of_actual {C B D J : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B) (hd : 0 ≤ D) (hj : 0 ≤ J)
    (h : ∀ᶠ t : ℕ in atTop, Even t → ActualInput C B D J t) : MainStatement := by
  apply of_split hc hb hd hj
  filter_upwards [h,eventual_insertion_price,eventually_ge_atTop (2:ℕ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with t g price ht hn
  intro even
  change 1 ≤ log t at hn
  let R := 100*log t
  let T := 100000*R*log t
  let L := √(t:ℝ)*T
  let η := 1/((t:ℝ)*T^2)
  have p : 2 ≤ (t:ℝ) := by exact_mod_cast ht
  have hp : 0 < (t:ℝ) := by linarith
  have rp : 0 < R := by unfold R; linarith
  have tp : 1 ≤ T := one_le_mul_of_one_le_of_one_le (by unfold R; linarith) hn
  have ep : 0 < η := by unfold η; positivity
  have eu : η < 1 := by
    rw [show η = 1/((t:ℝ)*T^2) from rfl,div_lt_one (by positivity)]
    exact (by linarith : 1 < (t:ℝ)).trans_le (le_mul_of_one_le_right hp.le (one_le_pow₀ tp))
  obtain ⟨A,⟨ma,sa,⟨v,va,hv⟩,ta,strip,stable,near⟩,bad⟩ := g even
  refine ⟨A,v,ma,sa,va,hv,ta,strip,stable,near,?_⟩
  intro s
  obtain ⟨X,loss,w,cut,hx,empty⟩ := bad s
  have count : ((t-1:ℕ):ℝ)+1 = (t:ℝ) := by exact_mod_cast (by omega : t-1+1=t)
  have base := bad_baseline (L := L) s hn (by rw [count]) rfl tp rfl
    (by unfold L; rw [count,mul_pow,Real.sq_sqrt hp.le]) ep eu price
  refine ⟨controlledLabels R (log t) L s,X,loss,w,?_,base,cut,hx,?_⟩
  · intro y
    exact good_split tp y.val.1.property sa η y.val.2 y.property
  · exact empty.imp id fun a => ⟨a.1,a.2,trivial⟩

#print axioms of_actual
end LongRunVariance.Symbol
