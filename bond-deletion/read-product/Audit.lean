import Checks

/-! Inspect the direct statements in an independent importer. -/

#check ReadProduct.weighted_domination
#check ReadProduct.read_k_domination
#check ReadProduct.probability_tables
#check ReadProduct.product_average
#check ReadProduct.copies_model
#check ReadProduct.copies_violate
#check ReadProduct.read_k_sharp

#print axioms ReadProduct.bitMass
#print axioms ReadProduct.bitAverage
#print axioms ReadProduct.weightedBits
#print axioms ReadProduct.bitExtension
#print axioms ReadProduct.bitAverage_empty
#print axioms ReadProduct.bitAverage_congr
#print axioms ReadProduct.bitAverage_insert
#print axioms ReadProduct.bitAverage_const
#print axioms ReadProduct.bitMass_nonneg
#print axioms ReadProduct.bitMass_sum
#print axioms ReadProduct.bitAverage_mono
#print axioms ReadProduct.bitAverage_union
#print axioms ReadProduct.bitAverage_vertex
#print axioms ReadProduct.bitAverage_mono_bias
#print axioms ReadProduct.continuous_weightedBits
#print axioms ReadProduct.continuousOn_bitExtension
#print axioms ReadProduct.bitExtension_vertex
#print axioms ReadProduct.bitProduct
#print axioms ReadProduct.bitDelta
#print axioms ReadProduct.bitMass_factor
#print axioms ReadProduct.weightedBits_difference
#print axioms ReadProduct.weightedBits_update_of_notMem
#print axioms ReadProduct.weightedBits_update
#print axioms ReadProduct.hasDerivAt_weightedBits
#print axioms ReadProduct.bitDelta_nonneg
#print axioms ReadProduct.antitoneOn_bitDelta
#print axioms ReadProduct.bitProduct_pos
#print axioms ReadProduct.bitProduct_mono
#print axioms ReadProduct.bitProduct_le_scale
#print axioms ReadProduct.bitProduct_ratio_le
#print axioms ReadProduct.exists_max_ratio
#print axioms ReadProduct.faceTest_weightedBits
#print axioms ReadProduct.faceTest_bitExtension
#print axioms ReadProduct.pow_mem_cube
#print axioms ReadProduct.monotoneOn_bitExtension
#print axioms ReadProduct.frozenTest
#print axioms ReadProduct.monotone_frozenTest
#print axioms ReadProduct.bitAverage_piecewise
#print axioms ReadProduct.bitExtension_piecewise
#print axioms ReadProduct.continuousOn_bitExtension_piecewise
#print axioms ReadProduct.faceTest_bitExtension_piecewise
#print axioms ReadProduct.block_average
#print axioms ReadProduct.coin
#print axioms ReadProduct.coin_associated
#print axioms ReadProduct.copies
#print axioms ReadProduct.copies_model
#print axioms ReadProduct.allTrue
#print axioms ReadProduct.monotone_allTrue
#print axioms ReadProduct.copies_intersection
#print axioms ReadProduct.probability_tables
#print axioms ReadProduct.weighted_domination
#print axioms ReadProduct.read_k_domination
#print axioms ReadProduct.associated_jensen
#print axioms ReadProduct.FaceTest
#print axioms ReadProduct.product_average
#print axioms ReadProduct.product_total
#print axioms ReadProduct.sum_resample
#print axioms ReadProduct.copies_violate
#print axioms ReadProduct.read_k_sharp
#print axioms ReadProduct.sum_support
#print axioms ReadProduct.support_total
#print axioms ReadProduct.support_association
#print axioms ReadChecks.observed
#print axioms ReadChecks.weight
#print axioms ReadChecks.observed_mono
#print axioms ReadChecks.observed_reads
#print axioms ReadChecks.local_weight
#print axioms ReadChecks.total_weight
#print axioms ReadChecks.observed_marginal
#print axioms ReadChecks.overlapping
#print axioms ReadChecks.zero_mass
#print axioms ReadChecks.empty
