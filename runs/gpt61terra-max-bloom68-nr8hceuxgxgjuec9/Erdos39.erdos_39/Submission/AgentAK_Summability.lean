import Submission.AgentAK_Moment
import Submission.AgentAK_Exponents
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Summable mixed-collision first moment

This file combines the checked candidate count, individual slope-event
probability, and explicit power budget.  The result is an unconditional
summable first-moment estimate for the actual conflict graph.
-/

open Filter MeasureTheory Asymptotics
open scoped ENNReal

namespace AgentAK

/-- The normalized contribution from one lower stage is at most `2^(-2j)`.
If the lower stage is not eligible, there are no candidate quadruples. -/
theorem candidate_normalized_le (i j : ℕ) (hj : 50 ≤ j) :
    (2 * ((mixedCandidates i j).card : ℝ≥0∞) * uniformMixedProbability i j) /
        (threeEighthsPopulation j : ℝ≥0∞) ≤ ((1 : ℝ≥0∞)/2)^(2*j) := by
  classical
  by_cases he : eligibleStages i j
  · let A : ℕ := 2*(mixedCandidates i j).card*(4*realPrecision i+256*primeTop j)
    let B : ℕ := realPrecision j*threeEighthsPopulation j
    let C : ℕ := 2^(2*j)
    have hcard := mixedCandidates_card i j
    have hnat : A*C ≤ B := by
      dsimp [A, B, C]
      calc
        _ ≤ 2*(primeTop j*primeTop i*(3*mixedWindow i j))*
            (4*realPrecision i+256*primeTop j)*2^(2*j) := by gcongr
        _ ≤ _ := mixed_combined_budget i j hj he
    have hcast : (A : ℝ≥0∞)*(C : ℝ≥0∞) ≤ (B : ℝ≥0∞) := by exact_mod_cast hnat
    have hBpos : 0 < B := by dsimp [B, realPrecision, threeEighthsPopulation]; positivity
    have hCpos : 0 < C := by dsimp [C]; positivity
    have hB0 : (B : ℝ≥0∞) ≠ 0 := by exact_mod_cast hBpos.ne'
    have hC0 : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hCpos.ne'
    have hrat : (A : ℝ≥0∞)/(B : ℝ≥0∞) ≤ (1 : ℝ≥0∞)/(C : ℝ≥0∞) := by
      apply (ENNReal.div_le_iff hB0 (ENNReal.natCast_ne_top B)).2
      rw [one_div, mul_comm ((C : ℝ≥0∞)⁻¹) (B : ℝ≥0∞), ← div_eq_mul_inv]
      apply (ENNReal.le_div_iff_mul_le (Or.inl hC0)
        (Or.inl (ENNReal.natCast_ne_top C))).2
      exact hcast
    have hInv : ((realPrecision j : ℝ≥0∞) * (threeEighthsPopulation j : ℝ≥0∞))⁻¹ =
        (realPrecision j : ℝ≥0∞)⁻¹ * (threeEighthsPopulation j : ℝ≥0∞)⁻¹ :=
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))
    have hleft :
        (2 * ((mixedCandidates i j).card : ℝ≥0∞) * uniformMixedProbability i j) /
          (threeEighthsPopulation j : ℝ≥0∞) = (A : ℝ≥0∞)/(B : ℝ≥0∞) := by
      simp [uniformMixedProbability, A, B, Nat.cast_mul, div_eq_mul_inv, hInv,
        mul_assoc, mul_left_comm, mul_comm]
    have hright : (1 : ℝ≥0∞)/(C : ℝ≥0∞) = ((1 : ℝ≥0∞)/2)^(2*j) := by
      simp [C, one_div, ENNReal.inv_pow]
    rw [hleft, ← hright]
    exact hrat
  · have hz : mixedCandidates i j = ∅ := by simp [mixedCandidates, he]
    simp [hz]

/-- A useful geometric contraction when summing at most `j` lower stages. -/
theorem index_mul_geometric (j : ℕ) :
    (j : ℝ≥0∞) * ((1 : ℝ≥0∞)/2)^(2*j) ≤ ((1 : ℝ≥0∞)/2)^j := by
  have hj : (j : ℝ≥0∞) ≤ (2 : ℝ≥0∞)^j := by
    have hn : j ≤ 2^j := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast hn
  have htwo : (2 : ℝ≥0∞) * ((1 : ℝ≥0∞)/2) = 1 := by
    simpa only [one_div] using ENNReal.mul_inv_cancel (show (2 : ℝ≥0∞) ≠ 0 by norm_num)
      (by norm_num)
  calc
    _ ≤ (2 : ℝ≥0∞)^j * ((1 : ℝ≥0∞)/2)^(2*j) := mul_le_mul_left hj _
    _ = ((2 : ℝ≥0∞) * ((1 : ℝ≥0∞)/2))^j * ((1 : ℝ≥0∞)/2)^j := by
      rw [show 2*j = j+j by omega, pow_add, mul_pow]
      simp only [mul_assoc]
    _ = _ := by rw [htwo]; simp

/-- Explicit normalized first-moment decay at every sufficiently large
stage, for the actual edge graph and the actual normalized Lebesgue law. -/
theorem realLog_normalized_first_moment_le (j : ℕ) (hj : 50 ≤ j) :
    (∫⁻ α, twiceConflictCount realLogTower j α ∂slopeMeasure) /
      (threeEighthsPopulation j : ℝ≥0∞) ≤ ((1 : ℝ≥0∞)/2)^j := by
  have hE := expected_conflictPairs_le_candidates j
  have hTwice :
      (∫⁻ α, twiceConflictCount realLogTower j α ∂slopeMeasure) =
        2 * (∫⁻ α, ((AgentP.conflictPairs (realLogTower α) j).card : ℝ≥0∞) ∂slopeMeasure) := by
    simp only [twiceConflictCount, Nat.cast_mul, Nat.cast_ofNat]
    exact lintegral_const_mul' 2 _ (by norm_num)
  calc
    _ = 2 * (∫⁻ α, ((AgentP.conflictPairs (realLogTower α) j).card : ℝ≥0∞) ∂slopeMeasure) /
        (threeEighthsPopulation j : ℝ≥0∞) := by rw [hTwice]
    _ ≤ (2 * ∑ i ∈ Finset.range j,
        ((mixedCandidates i j).card : ℝ≥0∞) * uniformMixedProbability i j) /
          (threeEighthsPopulation j : ℝ≥0∞) :=
      ENNReal.div_le_div_right (mul_le_mul_right hE 2) _
    _ = ∑ i ∈ Finset.range j,
        (2 * ((mixedCandidates i j).card : ℝ≥0∞) * uniformMixedProbability i j) /
          (threeEighthsPopulation j : ℝ≥0∞) := by
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ ≤ ∑ _i ∈ Finset.range j, ((1 : ℝ≥0∞)/2)^(2*j) :=
      Finset.sum_le_sum (by intro i hi; exact candidate_normalized_le i j hj)
    _ = (j : ℝ≥0∞) * ((1 : ℝ≥0∞)/2)^(2*j) := by simp [nsmul_eq_mul]
    _ ≤ _ := index_mul_geometric j

/-- Concrete starting point combining the Chebyshev reservoir threshold
with the numerical stage threshold. -/
noncomputable def realLogProofStart : ℕ := max realLogStart 50

theorem realLogProofStart_spec (i : ℕ) (hi : realLogProofStart ≤ i) (α : Slope) :
    threeEighthsPopulation i ≤ (realLogTower α i).card :=
  realLogStart_spec i ((le_max_left _ _).trans hi) α

/-- The numerical first-moment series required by the previous reduction is
finite. No independence, prime progression theorem, or extra assumption is
used. -/
theorem realLog_first_moment_summable :
    (∑' n,
      (∫⁻ α, twiceConflictCount realLogTower (n+realLogProofStart) α ∂slopeMeasure) /
        (threeEighthsPopulation (n+realLogProofStart) : ℝ≥0∞)) ≠ ∞ := by
  have hle (n : ℕ) :
      (∫⁻ α, twiceConflictCount realLogTower (n+realLogProofStart) α ∂slopeMeasure) /
          (threeEighthsPopulation (n+realLogProofStart) : ℝ≥0∞) ≤
        ((1 : ℝ≥0∞)/2)^n := by
    have h50 : 50 ≤ n+realLogProofStart := by
      dsimp [realLogProofStart]
      have hh := le_max_right realLogStart 50
      omega
    calc
      _ ≤ ((1 : ℝ≥0∞)/2)^(n+realLogProofStart) :=
        realLog_normalized_first_moment_le _ h50
      _ = ((1 : ℝ≥0∞)/2)^n * ((1 : ℝ≥0∞)/2)^realLogProofStart := pow_add _ _ _
      _ ≤ ((1 : ℝ≥0∞)/2)^n * 1 := by
        exact mul_le_mul_right (pow_le_one₀ (by positivity) (by norm_num)) _
      _ = _ := by simp
  have hsum := ENNReal.tsum_le_tsum hle
  have hgeo : (∑' n : ℕ, ((1 : ℝ≥0∞)/2)^n) < ∞ :=
    tsum_geometric_lt_top.mpr (by norm_num)
  exact ne_of_lt (lt_of_le_of_lt hsum hgeo)

#print axioms candidate_normalized_le
#print axioms index_mul_geometric
#print axioms realLog_normalized_first_moment_le
#print axioms realLog_first_moment_summable

end AgentAK
