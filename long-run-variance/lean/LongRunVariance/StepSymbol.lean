import LongRunVariance.LatticeScale
import LongRunVariance.LogEntire
import LongRunVariance.LogStrip

namespace LongRunVariance.Symbol.Propagation
noncomputable section
open Real
open scoped ComplexConjugate

def stepSymbol (n : ℕ) (R : ℝ) (z : ℂ) :=
  latticeFactor R z * Complex.exp (centered R z / n)

lemma symbol_zero {R : ℝ} (hr : 1 ≤ R) (h : latticeCost R ≤ 1) (n : ℕ) :
    stepSymbol n R 0 = 1 := by
  simp [stepSymbol,latticeFactor,div_self (lattice_ne hr h),centered]

lemma symbol_diff {R : ℝ} (hr : 1 ≤ R) (n : ℕ) {z : ℂ} (hz : |z.im| ≤ 2/R) :
    DifferentiableAt ℂ (stepSymbol n R) z := by
  have g := (log_entire (zero_lt_one.trans_le hr) z).sub_const (analyticLog R 0)
  exact ((latticeRaw_diff hr hz).div_const _).mul ((g.div_const (n:ℂ)).cexp)

lemma symbol_anti {R : ℝ} (hr : 1 ≤ R) (n : ℕ) (z : ℂ) :
    stepSymbol n R (z+2*π) = -stepSymbol n R z := by
  simp only [stepSymbol,latticeFactor,latticeRaw_anti,centered,
    analyticLog_period (zero_lt_one.trans_le hr) z,neg_div,neg_mul]

lemma symbol_even (n : ℕ) (R : ℝ) (z : ℂ) :
    stepSymbol n R (-z) = stepSymbol n R z := by
  simp only [stepSymbol,latticeFactor,latticeRaw,latticeArgument,neg_div,Complex.cos_neg,
    centered,analyticLog_even]

lemma raw_conj (R : ℝ) (z : ℂ) : conj (latticeRaw R z) = latticeRaw R (conj z) := by
  simp only [latticeRaw,disc,latticeArgument,map_div₀,map_add,map_sub,map_one,map_ofNat,
    map_mul,Complex.conj_ofReal,← Complex.exp_conj,← Complex.cos_conj]

lemma symbol_conj (n : ℕ) (R : ℝ) (z : ℂ) :
    conj (stepSymbol n R z) = stepSymbol n R (conj z) := by
  simp only [stepSymbol,latticeFactor,centered,map_mul,map_div₀,map_natCast,
    map_sub,raw_conj,← analyticLog_conj,← Complex.exp_conj,map_zero]

#print axioms symbol_zero
#print axioms symbol_diff
#print axioms symbol_anti
#print axioms symbol_even
#print axioms symbol_conj
end
end LongRunVariance.Symbol.Propagation
