-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Prediction

/-! Every definition in the statement, the statements and their axioms. The expected output is in
    audit.txt. -/
#print Prediction.Symbol
#print Prediction.Symbol.kernel
#print Prediction.IsDPP
#print Prediction.others
#print Prediction.bit
#print Prediction.IsVersion
#print Prediction.trig
#print Prediction.Integrability
#print Prediction.Theorem1
#check @Prediction.volume_eq
#check @Prediction.trig_zero_iff
#check @Prediction.theorem1
#check @Prediction.prediction
#check @Prediction.necessity
#check @Prediction.sufficiency
#check @Prediction.finite_range
#check @Prediction.integrability_iff
#check @Prediction.Symbol.exists_unique
#check @Prediction.Symbol.stationary
#check @Prediction.Symbol.swap_dpp
#check @Prediction.Symbol.strict
#check @Prediction.Symbol.lower_bound
#check @Prediction.Symbol.word_small
#check @Prediction.Symbol.box_bounds
#check @Prediction.ae_good
#check @Prediction.Good.agree
#print axioms Prediction.theorem1
#print axioms Prediction.prediction
#print axioms Prediction.necessity
#print axioms Prediction.sufficiency
#print axioms Prediction.finite_range
#print axioms Prediction.integrability_iff
#print axioms Prediction.trig_zero_iff
#print axioms Prediction.Symbol.exists_unique
#print axioms Prediction.Symbol.stationary
#print axioms Prediction.Symbol.lower_bound
#print axioms Prediction.Symbol.box_bounds
#print axioms Prediction.ae_good
#print axioms Prediction.Good.agree
