import LongRunVariance.GeometryMain
import LongRunVariance.MarkFit

noncomputable section
namespace LongRunVariance.Symbol
open Real Filter Propagation

theorem eventual_geometry : ∀ᶠ t : ℕ in atTop, InsertionGeometry t := by
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with t ht hn
  change 1 ≤ log t at hn
  let R := 100*log t
  let T := 100000*R*log t
  have a : 1 ≤ R := by unfold R; linarith
  have b : 1 ≤ T := one_le_mul_of_one_le_of_one_le (by linarith) hn
  have hp : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have size : ((t-1:ℕ):ℝ)+1 = (t:ℝ) := by exact_mod_cast (by omega : t-1+1=t)
  have h : T*(1/(100*R)) = 1000*log t := by
    have r : 0 < R := by linarith
    unfold T
    field_simp
    <;> ring
  have u : 1/(100*R) ≤ log t := by
    apply le_trans _ hn
    rw [div_le_one (by linarith : 0 < 100*R)]
    linarith
  intro hr s
  exact geometry_of_fit hr (by linarith : 0 ≤ log t) b h u
    (by rw [size,mul_pow,Real.sq_sqrt hp.le]) (fitted_all hr _ _ _ s)

theorem of_signed_steps {C B D J : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B) (hd : 0 ≤ D) (hj : 0 ≤ J)
    (symbol : ∀ᶠ t : ℕ in atTop, Even t → SignedStepInput C B D J t) : MainStatement :=
  of_geometry hc hb hd hj symbol (eventual_geometry.mono fun _ h _ => h)

#print axioms eventual_geometry
#print axioms of_signed_steps
end LongRunVariance.Symbol
