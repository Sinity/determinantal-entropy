-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import WeightedReads

/-! The final statements and the axioms behind them. `check.sh` compares the output with `audit.txt`. -/

namespace WeightedReads

#check @weighted
#check @weighted_value
#check @equal_budgets
#check @equal_budgets_bits
#check @value_example
#check @exists_law
#check @leastLoss_window
#check @leastLoss_whole
#check @leastLoss_attained
#check @leastLoss_le_seed
#check @excess_nonneg
#check @excess_antitone
#check @excess_eq_zero
#check @excess_eq_sub

#print axioms weighted
#print axioms weighted_value
#print axioms equal_budgets
#print axioms equal_budgets_bits
#print axioms value_example
#print axioms exists_law
#print axioms leastLoss_window
#print axioms leastLoss_whole
#print axioms leastLoss_attained
#print axioms leastLoss_le_seed
#print axioms excess_nonneg
#print axioms excess_antitone
#print axioms excess_eq_zero
#print axioms excess_eq_sub

end WeightedReads
