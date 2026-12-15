import Submission.SpectralFinal

/-!
# Axiom audit of the main spectral results

Compiling this module prints the transitive logical dependencies of the principal
height, infinite-product, gap, effectivity, and finiteness declarations.
-/

#print axioms Erdos1003.Spectral.height_totient
#print axioms Erdos1003.Spectral.two_pow_height_le
#print axioms Erdos1003.Spectral.height_F5_exact
#print axioms Erdos1003.Spectral.ratioHeight_F5_exact
#print axioms Erdos1003.Spectral.ratHeight_normalizedTotient
#print axioms Erdos1003.Spectral.fermatLimit_injective
#print axioms Erdos1003.Spectral.fermatLimit_square_rational_iff_eventually_constant
#print axioms Erdos1003.Spectral.signed_fermat_product_rational_iff_eventually_constant
#print axioms Erdos1003.Spectral.fermat_ratio_rational_iff_eventual_sign
#print axioms Erdos1003.Spectral.fermatPrime_ratio_height_trichotomy
#print axioms Erdos1003.Spectral.bounded_prime_products_tendsto
#print axioms Erdos1003.Spectral.normalizedTotient_spectral_factorization
#print axioms Erdos1003.Spectral.nonFermat_uniform_gap_real
#print axioms Erdos1003.Spectral.nonFermat_uniform_gap_rat
#print axioms Erdos1003.Spectral.collisions_bounded_nonFermat_finite
#print axioms Erdos1003.Spectral.collisions_bounded_oddOmega_finite
#print axioms Erdos1003.Spectral.collision_nonFermat_count_le
#print axioms Erdos1003.Spectral.zero_nonFermat_uniform_gap
#print axioms Erdos1003.Spectral.collision_odd_nonFermat_zero_exact
#print axioms Erdos1003.Spectral.collision_oddOmega_zero_exact
#print axioms Erdos1003.Spectral.cutoffRadical_normalized_error
#print axioms Erdos1003.Spectral.cutoffCertifiedGap_le
#print axioms Erdos1003.Spectral.exists_positive_cutoffCertifiedGap
#print axioms Erdos1003.Spectral.effectiveGap_pos
#print axioms Erdos1003.Spectral.effectiveGap_le
#print axioms Erdos1003.Spectral.collision_lt_effectiveBound
#print axioms Erdos1003.Spectral.mem_effectiveNonFermatCollisions
#print axioms Erdos1003.Spectral.mem_effectiveOddOmegaCollisions
#print axioms Erdos1003.Spectral.effectiveNonFermatCollisions_zero_exact
#print axioms Erdos1003.Spectral.effectiveOddOmegaCollisions_zero_exact
#print axioms Erdos1003.Spectral.collisions_fixed_totient_part_finite
#print axioms Erdos1003.Spectral.doubling_collisions_finite
#print axioms Erdos1003.Spectral.collision_fixedPart_lt_effectiveBound
#print axioms Erdos1003.Spectral.mem_effectiveFixedPartCollisions
#print axioms Erdos1003.Spectral.doubling_exponent_lt_effectiveBound
#print axioms Erdos1003.Spectral.mem_effectiveDoublingCollisions
#print axioms Erdos1003.Spectral.effectiveFixedPartCollisions_one_exact
