import LongRunVariance.LatticeProduct
import LongRunVariance.ErrorWave

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real Finset

def shiftedProduct {n : ℕ} (R : ℝ) (w : Fin n → ℂ) (t : ℝ) :=
  ∏ i, stepSymbol n R (t+w i)

def rescale {n : ℕ} (R : ℝ) (w : Fin n → ℂ) (i : Fin n) := (R:ℂ)*w i

lemma average_identity {n : ℕ} {R : ℝ} (h : SymbolScale n R) (w : Fin n → ℂ) (t : ℝ) :
    (∑ i, centered R (t+w i)/(n:ℂ)) =
      (logBase (1/R^8) t:ℂ) + averageError R (rescale R w) t := by
  have p : (n:ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  simp only [centered,log_translate h.rpos,averageError,Pi.sub_apply,JetCap.average,
    logDifference,rescale,← Finset.sum_div,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp
  <;> ring

lemma product_identity {n : ℕ} {R : ℝ} (h : SymbolScale n R) (w : Fin n → ℂ) (t : ℝ) :
    shiftedProduct R w t = latticeProd R w t * (thickWave R t *
      Complex.exp (averageError R (rescale R w) t)) := by
  have p := h.rpos
  unfold shiftedProduct latticeProd
  simp only [stepSymbol,prod_mul_distrib,← Complex.exp_sum,average_identity h,
    Complex.exp_add,logBase,← Complex.ofReal_exp,exp_log (thick_pos (by positivity : 0 < 1/R^8) t)]
  rfl

lemma product_period {n : ℕ} {R : ℝ} (h : SymbolScale n R) (e : Even n) (w : Fin n → ℂ) :
    Function.Periodic (shiftedProduct R w) (2*π) := by
  intro t
  have a (i : Fin n) : stepSymbol n R (((t+2*π:ℝ):ℂ)+w i) = -stepSymbol n R (t+w i) := by
    push_cast
    rw [add_right_comm,symbol_anti h.large]
  simp only [shiftedProduct,a,prod_neg,card_univ,Fintype.card_fin,e.neg_one_pow,one_mul]

#print axioms product_identity
#print axioms product_period
end
end LongRunVariance.Symbol.Propagation
