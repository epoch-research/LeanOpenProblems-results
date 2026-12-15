import Submission.GPY.SiegelRealValue

/-!
# Unconditional distribution inputs for GPY

This file exposes the distribution statements separately from the final gap
theorem: quantitative PNT, maximal small-conductor Siegel--Walfisz, and the
fixed-power level of Bombieri--Vinogradov below `1/2`.  They are consequences
of the verified zeta/character contours and the primitive-character Vaughan
mean, not axioms.
-/

set_option maxHeartbeats 20000000
namespace GPY.UnconditionalDistribution
open GPY.SiegelRealValue GPY.RealValueReduction GPY.NonrealSiegelWalfisz
open GPY.SWComponents GPY.SmallConductors GPY.BVStandard GPY.BVFromSW
open GPY.BVQuantitative GPY.ZetaContourControl

/-- Quantitative prime number theorem with every fixed logarithmic saving. -/
theorem quantitativePNT : QuantitativePNT := GPY.ZetaContourControl.quantitativePNT

/-- The value-dependent contour now gives the unconditional real-character
Siegel--Walfisz estimate. -/
theorem realCharacterSW : RealCharacterSW :=
  realCharacterSW_of_value (polylogRealLValue_of_siegel siegelRealLValue)

/-- Uniform maximal Siegel--Walfisz for all primitive characters of
polylogarithmic conductor, including the centered conductor-one case. -/
theorem smallConductorSiegelWalfisz : SmallConductorSiegelWalfisz :=
  maximalSW_iff_components.mpr ⟨quantitativePNT, nonprincipalSW_iff_real.mpr realCharacterSW⟩

/-- Bombieri--Vinogradov at every fixed power below `1/2`, for maximal
progression errors with the endpoint and normalization used in this project. -/
theorem powerLevelBombieriVinogradov : PowerLevelEndpointBV :=
  powerBV_of_SW smallConductorSiegelWalfisz

/-- The specialized maximal BV estimate used directly in the GPY moment. -/
theorem gpyMaxBV : GPYMaxBV :=
  gpyMaxBV_of_powerLevelEndpointBV powerLevelBombieriVinogradov

#print axioms quantitativePNT
#print axioms realCharacterSW
#print axioms smallConductorSiegelWalfisz
#print axioms powerLevelBombieriVinogradov
#print axioms gpyMaxBV
end GPY.UnconditionalDistribution
