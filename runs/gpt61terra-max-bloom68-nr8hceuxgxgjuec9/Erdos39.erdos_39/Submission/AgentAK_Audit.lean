import Submission.AgentAK_LimDensity

/-! Exhaustive named-declaration axiom audit for the AgentAK construction. -/

-- AgentAK_Coherence.lean
#print axioms AgentAK.reversedRealRadix_weight
#print axioms AgentAK.realLogDigit_eq_common_prefix
#print axioms AgentAK.realLogDigit_coherent
#print axioms AgentAK.realLog_mixed_digit_reflection
#print axioms AgentAK.realLog_mixed_prefix_reflection
#print axioms AgentAK.realTailModulus
#print axioms AgentAK.realPrecision_mul_tail
#print axioms AgentAK.realLog_mixed_suffix_remainder
#print axioms AgentAK.equal_floor_remainders_near_integer
#print axioms AgentAK.realLog_mixed_suffix_near_integer

-- AgentAK_Concrete.lean
#print axioms AgentAK.slopeInterval
#print axioms AgentAK.Slope
#print axioms AgentAK.slopeMeasure
#print axioms AgentAK.slopeMeasure_probability
#print axioms AgentAK.realLogTower
#print axioms AgentAK.realLogStart
#print axioms AgentAK.realLogStart_spec
#print axioms AgentAK.realLogTower_sidon_stages
#print axioms AgentAK.realLogTower_categories
#print axioms AgentAK.realLogTower_bound
#print axioms AgentAK.realLogDeletedSet
#print axioms AgentAK.realLogDeletedSet_sidon
#print axioms AgentAK.realLogDeletedSet_infinite
#print axioms AgentAK.realLogDeletedSet_infinite_sidon
#print axioms AgentAK.realLogDeletedSet_of_eventual_conflicts
#print axioms AgentAK.realLog_threeEighths_of_summable_bad_stages
#print axioms AgentAK.exists_threeEighths_from_realLog_estimate

-- AgentAK_Counting.lean
#print axioms AgentAK.mixedWindow
#print axioms AgentAK.eligibleStages
#print axioms AgentAK.nearbySecond
#print axioms AgentAK.mixedCandidates
#print axioms AgentAK.mixedWindow_pos
#print axioms AgentAK.mixedWindow_dominates
#print axioms AgentAK.primeBand_product_injOn
#print axioms AgentAK.nearbySecond_card
#print axioms AgentAK.realLogLabels_card_le_top
#print axioms AgentAK.mixedCandidates_card
#print axioms AgentAK.mem_mixedCandidates
#print axioms AgentAK.mixedEvent_mem_candidates

-- AgentAK_Deletion.lean
#print axioms AgentAK.deletedUnion
#print axioms AgentAK.StageCategories
#print axioms AgentAK.deletedStage_card_le_count
#print axioms AgentAK.half_raw_le_twice_survivors
#print axioms AgentAK.deletion_all_scale_power
#print axioms AgentAK.exists_completed_stage
#print axioms AgentAK.threeEighthsCutoff
#print axioms AgentAK.threeEighthsPopulation
#print axioms AgentAK.threeEighthsCutoff_strictMono
#print axioms AgentAK.threeEighths_endpoint
#print axioms AgentAK.cubic_eighths_to_bigO
#print axioms AgentAK.deletedUnion_threeEighths
#print axioms AgentAK.deletion_threeEighths

-- AgentAK_Density.lean
#print axioms AgentAK.rationalPowerThreshold
#print axioms AgentAK.sub_twoFifths_endpoint
#print axioms AgentAK.deletedUnion_sub_twoFifths_power
#print axioms AgentAK.rational_power_lower
#print axioms AgentAK.realLog_good_all_rational
#print axioms AgentAK.sub_twoFifths_rational_cofinal
#print axioms AgentAK.realLog_good_all_sub_twoFifths
#print axioms AgentAK.ae_realLog_sub_twoFifths
#print axioms AgentAK.exists_sidon_eventually_sub_twoFifths
#print axioms AgentAK.exists_sidon_all_twoFifths_sub_eps

-- AgentAK_Exponents.lean
#print axioms AgentAK.eligibleStages_quadratic
#print axioms AgentAK.mixed_budget_precision
#print axioms AgentAK.mixed_budget_frequency
#print axioms AgentAK.mixed_combined_budget

-- AgentAK_LimCoherence.lean
#print axioms AgentAKLim.reversedRealRadix_weight
#print axioms AgentAKLim.realLogDigit_eq_common_prefix
#print axioms AgentAKLim.realLogDigit_coherent
#print axioms AgentAKLim.realLog_mixed_digit_reflection
#print axioms AgentAKLim.realLog_mixed_prefix_reflection
#print axioms AgentAKLim.realTailModulus
#print axioms AgentAKLim.realPrecision_mul_tail
#print axioms AgentAKLim.realLog_mixed_suffix_remainder
#print axioms AgentAKLim.equal_floor_remainders_near_integer
#print axioms AgentAKLim.realLog_mixed_suffix_near_integer

-- AgentAK_LimConcrete.lean
#print axioms AgentAKLim.realLogTower
#print axioms AgentAKLim.realLogStart
#print axioms AgentAKLim.realLogStart_spec
#print axioms AgentAKLim.realLogTower_sidon_stages
#print axioms AgentAKLim.realLogTower_categories
#print axioms AgentAKLim.realLogTower_bound
#print axioms AgentAKLim.realLogDeletedSet
#print axioms AgentAKLim.realLogDeletedSet_sidon
#print axioms AgentAKLim.realLogDeletedSet_infinite

-- AgentAK_LimCounting.lean
#print axioms AgentAKLim.mixedWindow
#print axioms AgentAKLim.eligibleStages
#print axioms AgentAKLim.nearbySecond
#print axioms AgentAKLim.mixedCandidates
#print axioms AgentAKLim.mixedWindow_pos
#print axioms AgentAKLim.mixedWindow_dominates
#print axioms AgentAKLim.primeBand_product_injOn
#print axioms AgentAKLim.nearbySecond_card
#print axioms AgentAKLim.realLogLabels_card_le_top
#print axioms AgentAKLim.mixedCandidates_card
#print axioms AgentAKLim.mem_mixedCandidates
#print axioms AgentAKLim.mixedEvent_mem_candidates

-- AgentAK_LimDensity.lean
#print axioms AgentAKLim.limCutoff_strictMono
#print axioms AgentAKLim.deletedUnion_lim_power
#print axioms AgentAKLim.realLog_good_all_rational
#print axioms AgentAKLim.critical_rational_cofinal
#print axioms AgentAKLim.realLog_good_all_below_critical
#print axioms AgentAKLim.ae_realLog_all_below_critical
#print axioms AgentAKLim.exists_sidon_eventually_below_critical
#print axioms AgentAKLim.exists_sidon_sqrt_two_sub_one_sub_eps

-- AgentAK_LimExponents.lean
#print axioms AgentAKLim.eligibleStages_exponent
#print axioms AgentAKLim.eligible_critical_bound
#print axioms AgentAKLim.cubic_slack
#print axioms AgentAKLim.square_le_primeExponent
#print axioms AgentAKLim.critical_precision_exponent_budget
#print axioms AgentAKLim.mixed_budget_precision
#print axioms AgentAKLim.mixed_budget_frequency
#print axioms AgentAKLim.mixed_combined_budget

-- AgentAK_LimInterpolation.lean
#print axioms AgentAKLim.square_le_cube
#print axioms AgentAKLim.index_le_cube
#print axioms AgentAKLim.one_le_cube
#print axioms AgentAKLim.primeExponent_succ_le
#print axioms AgentAKLim.cube_succ_le
#print axioms AgentAKLim.guard_succ_le
#print axioms AgentAKLim.next_guarded_precision_le
#print axioms AgentAKLim.lim_endpoint_eventually

-- AgentAK_LimMain.lean
#print axioms AgentAKLim.realLog_bad_stage_probabilities_summable
#print axioms AgentAKLim.ae_realLog_eventually_small_conflicts

-- AgentAK_LimMeasurable.lean
#print axioms AgentAKLim.measurable_circularLogPrefix
#print axioms AgentAKLim.measurable_realLogDigit
#print axioms AgentAKLim.measurable_guardPack
#print axioms AgentAKLim.measurable_realLogCode
#print axioms AgentAKLim.measurable_realLogStages
#print axioms AgentAKLim.conflictPairs_congr_initial
#print axioms AgentAKLim.measurable_realLog_conflictCount
#print axioms AgentAKLim.aemeasurable_towerConflictCount

-- AgentAK_LimMixedStages.lean
#print axioms AgentAKLim.primeTop_le_later_bottom
#print axioms AgentAKLim.realLogLabels_pairwise_disjoint
#print axioms AgentAKLim.realLog_mixed_products_ne
#print axioms AgentAKLim.realLog_mixed_collision_product_gap
#print axioms AgentAKLim.one_le_abs_nat_difference
#print axioms AgentAKLim.realLog_nearby_mixed_unique
#print axioms AgentAKLim.realLog_mixed_collision_is_eligible

-- AgentAK_LimMoment.lean
#print axioms AgentAKLim.MixedQuad
#print axioms AgentAKLim.quadEvent
#print axioms AgentAKLim.activeMixedCandidates
#print axioms AgentAKLim.quadHighEdge
#print axioms AgentAKLim.coveredMixedEdges
#print axioms AgentAKLim.conflictPairs_subset_coveredMixedEdges
#print axioms AgentAKLim.conflictPairs_card_le_active
#print axioms AgentAKLim.activeMixedCandidates_card_indicator
#print axioms AgentAKLim.uniformMixedProbability
#print axioms AgentAKLim.quadEvent_measure_le_uniform
#print axioms AgentAKLim.expected_conflictPairs_le_candidates

-- AgentAK_LimPrimes.lean
#print axioms AgentAKLim.primeExponent
#print axioms AgentAKLim.primeTop
#print axioms AgentAKLim.primeBottom
#print axioms AgentAKLim.primeBand
#print axioms AgentAKLim.limPopulation
#print axioms AgentAKLim.precisionExponent
#print axioms AgentAKLim.limCutoff
#print axioms AgentAKLim.primeTop_eq_pow
#print axioms AgentAKLim.primeBottom_eq_pow
#print axioms AgentAKLim.limPopulation_eq_pow
#print axioms AgentAKLim.mem_primeBand
#print axioms AgentAKLim.primeExponent_strictMono
#print axioms AgentAKLim.sqrt_two_lt_two
#print axioms AgentAKLim.precisionExponent_zero
#print axioms AgentAKLim.precisionExponent_lower
#print axioms AgentAKLim.precisionExponent_upper
#print axioms AgentAKLim.precisionExponent_strictMono
#print axioms AgentAKLim.precisionExponent_ge_twice
#print axioms AgentAKLim.primeBand_population

-- AgentAK_LimStages.lean
#print axioms AgentAKLim.realWidth
#print axioms AgentAKLim.realRadix
#print axioms AgentAKLim.realPrecision
#print axioms AgentAKLim.realWidth_precision
#print axioms AgentAKLim.realRadix_product
#print axioms AgentAKLim.reversedRealRadix
#print axioms AgentAKLim.reversedRealRadix_product
#print axioms AgentAKLim.realLogDigit
#print axioms AgentAKLim.realLogDigit_lt
#print axioms AgentAKLim.realLogWeight
#print axioms AgentAKLim.realLogDigit_reconstruct
#print axioms AgentAKLim.realLogLabels
#print axioms AgentAKLim.realLogStages
#print axioms AgentAKLim.realLogStages_categories
#print axioms AgentAKLim.primeTop_eq_64_bottom
#print axioms AgentAKLim.realPrecision_large
#print axioms AgentAKLim.realLogLabels_spec
#print axioms AgentAKLim.realLogStage_code_injOn
#print axioms AgentAKLim.realLogStage_sidon
#print axioms AgentAKLim.realLogStage_card
#print axioms AgentAKLim.realLogStage_bound
#print axioms AgentAKLim.realLogStage_population

-- AgentAK_LimSummability.lean
#print axioms AgentAKLim.candidate_normalized_le
#print axioms AgentAKLim.index_mul_geometric
#print axioms AgentAKLim.realLog_normalized_first_moment_le
#print axioms AgentAKLim.realLogProofStart
#print axioms AgentAKLim.realLogProofStart_spec
#print axioms AgentAKLim.realLog_first_moment_summable

-- AgentAK_LimTailProbability.lean
#print axioms AgentAKLim.mixedEvent
#print axioms AgentAKLim.measurableSet_mixedEvent
#print axioms AgentAKLim.mixedEvent_subset_nearInteger
#print axioms AgentAKLim.mixedEvent_measure_le_frequency
#print axioms AgentAKLim.log_high_pair_gap
#print axioms AgentAKLim.mixedEvent_measure_le_arithmetic

-- AgentAK_Main.lean
#print axioms AgentAK.ae_realLog_eventually_small_conflicts
#print axioms AgentAK.ae_realLog_cubic_eighths
#print axioms AgentAK.exists_sidon_cubic_eighths
#print axioms AgentAK.exists_sidon_threeEighths

-- AgentAK_Measurable.lean
#print axioms AgentAK.measurable_circularLogPrefix
#print axioms AgentAK.measurable_realLogDigit
#print axioms AgentAK.measurable_guardPack
#print axioms AgentAK.measurable_realLogCode
#print axioms AgentAK.measurable_realLogStages
#print axioms AgentAK.conflictPairs_congr_initial
#print axioms AgentAK.measurable_realLog_conflictCount
#print axioms AgentAK.aemeasurable_towerConflictCount
#print axioms AgentAK.realLog_threeEighths_of_first_moment

-- AgentAK_MixedLog.lean
#print axioms AgentAK.log_nat_separation_difference
#print axioms AgentAK.circular_mixed_log_gap
#print axioms AgentAK.circular_mixed_product_gap

-- AgentAK_MixedStages.lean
#print axioms AgentAK.primeTop_le_later_bottom
#print axioms AgentAK.realLogLabels_pairwise_disjoint
#print axioms AgentAK.realLog_mixed_products_ne
#print axioms AgentAK.realLog_mixed_collision_product_gap
#print axioms AgentAK.one_le_abs_nat_difference
#print axioms AgentAK.realLog_nearby_mixed_unique
#print axioms AgentAK.realLog_mixed_collision_is_eligible

-- AgentAK_Moment.lean
#print axioms AgentAK.MixedQuad
#print axioms AgentAK.quadEvent
#print axioms AgentAK.activeMixedCandidates
#print axioms AgentAK.quadHighEdge
#print axioms AgentAK.coveredMixedEdges
#print axioms AgentAK.conflictPairs_subset_coveredMixedEdges
#print axioms AgentAK.conflictPairs_card_le_active
#print axioms AgentAK.activeMixedCandidates_card_indicator
#print axioms AgentAK.uniformMixedProbability
#print axioms AgentAK.quadEvent_measure_le_uniform
#print axioms AgentAK.expected_conflictPairs_le_candidates

-- AgentAK_Periodic.lean
#print axioms AgentAK.slopeNearInteger
#print axioms AgentAK.measurableSet_slopeNearInteger
#print axioms AgentAK.slopeNearInteger_measure_le

-- AgentAK_Primes.lean
#print axioms AgentAK.primeTop
#print axioms AgentAK.primeBottom
#print axioms AgentAK.primeBand
#print axioms AgentAK.mem_primeBand
#print axioms AgentAK.primeBottom_le_top
#print axioms AgentAK.primeBand_card_add
#print axioms AgentAK.eight_mul_square_le_two_pow
#print axioms AgentAK.chebyshev_pow_two_lower
#print axioms AgentAK.eventually_chebyshev_pow_two_upper
#print axioms AgentAK.bottom_exponent_tendsto
#print axioms AgentAK.primeBand_population

-- AgentAK_Probability.lean
#print axioms AgentAK.badStage
#print axioms AgentAK.twiceConflictCount
#print axioms AgentAK.ae_eventually_small_conflicts
#print axioms AgentAK.ae_eventually_small_conflicts_of_first_moment
#print axioms AgentAK.ae_threeEighths_of_summable_bad_stages
#print axioms AgentAK.ae_threeEighths_of_first_moment
#print axioms AgentAK.exists_threeEighths_of_first_moment

-- AgentAK_RealLog.lean
#print axioms AgentAK.circularLogPrefix
#print axioms AgentAK.circularLogPrefix_lt
#print axioms AgentAK.log_band_difference
#print axioms AgentAK.circular_prefix_sum_forces_product
#print axioms AgentAK.circular_prefix_prime_sidon
#print axioms AgentAK.circular_prefix_injOn

-- AgentAK_RealStages.lean
#print axioms AgentAK.realWidth
#print axioms AgentAK.realRadix
#print axioms AgentAK.realPrecision
#print axioms AgentAK.realWidth_precision
#print axioms AgentAK.realRadix_product
#print axioms AgentAK.reversedRealRadix
#print axioms AgentAK.reversedRealRadix_product
#print axioms AgentAK.realLogDigit
#print axioms AgentAK.realLogDigit_lt
#print axioms AgentAK.realLogWeight
#print axioms AgentAK.realLogDigit_reconstruct
#print axioms AgentAK.realLogLabels
#print axioms AgentAK.realLogStages
#print axioms AgentAK.realLogStages_categories
#print axioms AgentAK.primeTop_eq_64_bottom
#print axioms AgentAK.realPrecision_large
#print axioms AgentAK.realLogLabels_spec
#print axioms AgentAK.realLogStage_code_injOn
#print axioms AgentAK.realLogStage_sidon
#print axioms AgentAK.realLogStage_card
#print axioms AgentAK.realLogStage_bound
#print axioms AgentAK.realLogStage_population

-- AgentAK_Summability.lean
#print axioms AgentAK.candidate_normalized_le
#print axioms AgentAK.index_mul_geometric
#print axioms AgentAK.realLog_normalized_first_moment_le
#print axioms AgentAK.realLogProofStart
#print axioms AgentAK.realLogProofStart_spec
#print axioms AgentAK.realLog_first_moment_summable

-- AgentAK_TailProbability.lean
#print axioms AgentAK.mixedEvent
#print axioms AgentAK.measurableSet_mixedEvent
#print axioms AgentAK.mixedEvent_subset_nearInteger
#print axioms AgentAK.mixedEvent_measure_le_frequency
#print axioms AgentAK.log_high_pair_gap
#print axioms AgentAK.mixedEvent_measure_le_arithmetic
