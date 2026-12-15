import Submission.GPY.FourCharacterCoefficients
import Submission.GPY.PerronKernel
import Submission.GPY.MellinInversion

/-!
# An eighth-order positive smoothing kernel

The rational kernel `1 / (z(z+1)…(z+8))` has a simple pole at the origin
and rapid vertical decay.  Its scalar inverse Perron transform is the
nonnegative polynomial weight `(1-v)^8 / 8!` on `0 < v ≤ 1`.  This file
begins the elementary smoothing construction used in the
Siegel-type real-zero argument; no value lower bound is assumed here.
-/

open Complex Real Filter Finset Set
open scoped Topology BigOperators
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
namespace GPY.SiegelSmoothing

/-- Product of the nine linear factors in the smoothed Perron kernel. -/
noncomputable def poleProduct (z : ℂ) : ℂ := ∏ j ∈ Finset.range 9, (z + (j : ℂ))

/-- The eighth-order rational Perron kernel. -/
noncomputable def smoothKernel (z : ℂ) : ℂ := (poleProduct z)⁻¹

/-- The corresponding compactly supported polynomial weight. -/
noncomputable def positiveWeight (v : ℝ) : ℝ :=
  if 0 < v ∧ v ≤ 1 then (1 - v) ^ 8 / 40320 else 0

/-- The positive weight is nonnegative everywhere. -/
theorem positiveWeight_nonneg (v : ℝ) : 0 ≤ positiveWeight v := by
  unfold positiveWeight
  split_ifs <;> positivity

/-- The weight has a fixed strictly positive lower bound on the first half
of its support. -/
theorem positiveWeight_lower (v : ℝ) (hv : 0 < v) (hvhalf : v ≤ 1 / 2) :
    (1 / 2 : ℝ) ^ 8 / 40320 ≤ positiveWeight v := by
  rw [positiveWeight, if_pos ⟨hv, by linarith⟩]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact pow_le_pow_left₀ (by norm_num) (by linarith) 8

/-- The explicit binomial polynomial appearing in the residue sum. -/
theorem binomial_eight (v : ℂ) :
    (∑ j ∈ Finset.range 9, (-1 : ℂ) ^ j * (Nat.choose 8 j : ℂ) * v ^ j) =
      (1 - v) ^ 8 := by
  norm_num [Finset.sum_range_succ, Nat.choose]
  ring

/-- Partial fractions for the smoothed kernel. -/
theorem smoothKernel_partial_fraction (z : ℂ)
    (h : ∀ j ∈ Finset.range 9, z + (j : ℂ) ≠ 0) :
    smoothKernel z = (40320 : ℂ)⁻¹ *
      ∑ j ∈ Finset.range 9, (-1 : ℂ) ^ j * (Nat.choose 8 j : ℂ) / (z + (j : ℂ)) := by
  have h0 : z ≠ 0 := by simpa using h 0 (by norm_num)
  have h1 : z + 1 ≠ 0 := by simpa using h 1 (by norm_num)
  have h2 : z + 2 ≠ 0 := by simpa using h 2 (by norm_num)
  have h3 : z + 3 ≠ 0 := by simpa using h 3 (by norm_num)
  have h4 : z + 4 ≠ 0 := by simpa using h 4 (by norm_num)
  have h5 : z + 5 ≠ 0 := by simpa using h 5 (by norm_num)
  have h6 : z + 6 ≠ 0 := by simpa using h 6 (by norm_num)
  have h7 : z + 7 ≠ 0 := by simpa using h 7 (by norm_num)
  have h8 : z + 8 ≠ 0 := by simpa using h 8 (by norm_num)
  simp only [smoothKernel, poleProduct, Finset.prod_range_succ, Finset.prod_range_zero,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]
  field_simp
  <;> ring

#print axioms positiveWeight_nonneg
#print axioms positiveWeight_lower
#print axioms binomial_eight
#print axioms smoothKernel_partial_fraction
end GPY.SiegelSmoothing
