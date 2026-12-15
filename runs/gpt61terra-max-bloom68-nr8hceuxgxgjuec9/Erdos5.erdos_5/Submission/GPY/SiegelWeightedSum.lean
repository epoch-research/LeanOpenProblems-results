import Submission.GPY.SiegelSmoothing

/-!
# Positive smoothed Dirichlet sums

The polynomial kernel gives a finite sum with nonnegative terms for every
nonnegative coefficient sequence.  The coefficient at `1` gives a fixed
positive lower bound when the cutoff is at least `2`.  This elementary
lower bound is the input for the proposed real-zero argument.
-/

open Complex Real Finset ArithmeticFunction
open scoped ComplexOrder BigOperators
set_option maxHeartbeats 5000000
namespace GPY.SiegelWeightedSum
open GPY.SiegelSmoothing

/-- The coefficient at `n` in the smoothed Dirichlet sum. -/
noncomputable def weightedTerm (f : ℕ → ℂ) (β x : ℝ) (n : ℕ) : ℂ :=
  LSeries.term f (β : ℂ) n * (positiveWeight ((n : ℝ) / x) : ℂ)

/-- The finite smoothed sum, with the actual cutoff `n ≤ floor x`. -/
noncomputable def weightedSum (f : ℕ → ℂ) (β x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), weightedTerm f β x n

/-- Terms beyond the cutoff vanish. -/
theorem weightedTerm_eq_zero_of_floor_lt (f : ℕ → ℂ) (β x : ℝ) (hx : 0 < x)
    (n : ℕ) (hn : ⌊x⌋₊ < n) : weightedTerm f β x n = 0 := by
  have hxn : x < (n : ℝ) := (Nat.floor_lt hx.le).1 hn
  have hlarge : 1 < (n : ℝ) / x := (lt_div_iff₀ hx).2 (by linarith)
  have hw : positiveWeight ((n : ℝ) / x) = 0 := by
    rw [positiveWeight, if_neg]
    exact fun h => (not_le_of_gt hlarge) h.2
  simp [weightedTerm, hw]

/-- Nonnegative Dirichlet coefficients give nonnegative smoothed terms. -/
theorem weightedTerm_nonneg (f : ℕ → ℂ) (hf : ∀ n, 0 ≤ f n)
    (β x : ℝ) (n : ℕ) : 0 ≤ weightedTerm f β x n := by
  have hw : 0 ≤ (positiveWeight ((n : ℝ) / x) : ℂ) :=
    Complex.le_def.mpr ⟨positiveWeight_nonneg _, by simp⟩
  exact mul_nonneg (LSeries.term_nonneg (hf n) β) hw

/-- If the first coefficient is one, it alone gives a positive lower bound
uniformly for every cutoff `x ≥ 2`. -/
theorem weightedSum_lower (f : ℕ → ℂ) (hf : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (β x : ℝ) (hx : 2 ≤ x) :
    (1 / 2 : ℝ) ^ 8 / 40320 ≤ (weightedSum f β x).re := by
  have hxpos : 0 < x := by linarith
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hmem : 1 ∈ Finset.range (⌊x⌋₊ + 1) := Finset.mem_range.mpr (by omega)
  have hsingle := Finset.single_le_sum (f := weightedTerm f β x)
    (fun n hn => weightedTerm_nonneg f hf β x n) hmem
  have hre := (Complex.le_def.mp hsingle).1
  have hvpos : 0 < (1 : ℝ) / x := by positivity
  have hvhalf : (1 : ℝ) / x ≤ 1 / 2 := by
    apply (div_le_iff₀ hxpos).2
    linarith
  have hw := positiveWeight_lower (1 / x) hvpos hvhalf
  have hone : (weightedTerm f β x 1).re = positiveWeight (1 / x) := by
    simp [weightedTerm, LSeries.term_of_ne_zero (by norm_num : 1 ≠ 0), hf1]
  rw [hone] at hre
  exact hw.trans hre

#print axioms weightedTerm_eq_zero_of_floor_lt
#print axioms weightedTerm_nonneg
#print axioms weightedSum_lower
end GPY.SiegelWeightedSum
