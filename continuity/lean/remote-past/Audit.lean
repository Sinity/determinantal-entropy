-- Copyright 2026 Sinity
-- SPDX-License-Identifier: Apache-2.0
import Past

/-! Every definition in the statements, the statements and their axioms. The expected output is in
    audit.txt. -/
#print Past.Symbol
#print Past.Symbol.kernel
#print Past.IsDPP
#print Past.GM
#print Past.past
#print Past.bit
#print Past.IsVersion
#print Past.seen
#print Past.forced
#print Past.lower
#print Past.upper
#print Past.recent
#print Past.spread
#print Past.wordProb
#print Past.runProb
#print Past.blockEntropy
#print Past.lowerBound
#print Past.upperBound
#check @Past.remote_past
#check @Past.entropy_rate
#check @Past.certificate
#check @Past.discontinuity
#check @Past.Symbol.exists_unique
#check @Past.Symbol.tendsto_GM
#check @Past.Symbol.stationary
#check @Past.Symbol.swap_dpp
#check @Past.Strict.word_pos
#check @Past.Strict.extend
#check @Past.Strict.flip
#check @Past.Symbol.mean_le
#check @Past.Symbol.mean_lt
#check @Past.side
#print axioms Past.remote_past
#print axioms Past.entropy_rate
#print axioms Past.certificate
#print axioms Past.discontinuity
#print axioms Past.Symbol.exists_unique
#print axioms Past.Symbol.tendsto_GM
#print axioms Past.Symbol.stationary
#print axioms Past.Symbol.swap_dpp
#print axioms Past.Strict.word_pos
#print axioms Past.Strict.extend
#print axioms Past.Strict.flip
#print axioms Past.Symbol.mean_le
#print axioms Past.Symbol.mean_lt
#print axioms Past.side
#print axioms RemotePast.pinsker
#print axioms RemotePast.total_succ
#print axioms RemotePast.positive
#print axioms RemotePast.budget
#print axioms RemotePast.Side.run
#print axioms RemotePast.Side.likelihood
#print axioms RemotePast.Side.convergence
#print axioms RemotePast.Side.average
#print axioms RemotePast.width
#print axioms RemotePast.Side.log_run
#print axioms RemotePast.Side.vanish
#print axioms RemotePast.forgetting
#print axioms RemotePast.Side.nonneg
#print axioms RemotePast.sharp_at_one
