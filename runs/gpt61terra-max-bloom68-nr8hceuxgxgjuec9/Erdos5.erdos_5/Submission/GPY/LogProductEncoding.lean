import Submission.GPY.MaximalCutoffSieve

/-!
# Encoding a product cutoff by a finite logarithmic cutoff

For positive `m,n` with `mn ≤ Z`, a sufficiently fine discretization of
`log m` and `log n` turns every inequality `mn ≤ y` (`y ≤ Z`) into a
strict cutoff on the sum of the two integer labels.  The finite period is
quadratic in `Z`, so its logarithm is only `O(log Z)`.  This is an
independent elementary step toward the maximal bilinear large sieve.
-/

open Finset Real
open scoped BigOperators

set_option maxHeartbeats 1500000

namespace GPY.LogProductEncoding

/-- Resolution fine enough to separate two adjacent positive integers up to
`Z+1` after applying the logarithm. -/
def resolution (Z : ℕ) : ℕ := 4 * (Z + 1)

/-- A positive period larger than every encoded product in the box. -/
def period (Z : ℕ) : ℕ := resolution Z * (Z + 1) + 1

/-- Integer logarithmic label of one factor. -/
noncomputable def logLabel (Z n : ℕ) : ℕ :=
  ⌊(resolution Z : ℝ) * Real.log (n : ℝ)⌋₊

/-- The strict cutoff corresponding to a product endpoint. -/
noncomputable def logCutoff (Z y : ℕ) : ℕ :=
  ⌊(resolution Z : ℝ) * Real.log ((y + 1 : ℕ) : ℝ)⌋₊ - 2

theorem resolution_pos (Z : ℕ) : 0 < resolution Z := by
  unfold resolution
  omega

theorem period_pos (Z : ℕ) : 0 < period Z := by
  unfold period
  omega

/-- The logarithm increases by at least `1/(y+1)` from `y` to `y+1`. -/
theorem log_succ_sub_log_lower (y : ℕ) (hy : 0 < y) :
    1 / (((y + 1 : ℕ) : ℝ)) ≤
      Real.log (((y + 1 : ℕ) : ℝ)) - Real.log (y : ℝ) := by
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy
  have hsr : (0 : ℝ) < ((y + 1 : ℕ) : ℝ) := by positivity
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hsr hyr)
  rw [Real.log_div (ne_of_gt hsr) (ne_of_gt hyr)] at h
  have heq : 1 - (((y + 1 : ℕ) : ℝ) / (y : ℝ))⁻¹ =
      1 / (((y + 1 : ℕ) : ℝ)) := by
    push_cast
    field_simp
    <;> ring
  linarith

/-- The chosen resolution makes the logarithmic jump between adjacent
integers at least four units for all endpoints in the box. -/
theorem scaled_log_gap (Z y : ℕ) (hy : 0 < y) (hyZ : y ≤ Z) :
    4 ≤ (resolution Z : ℝ) *
      (Real.log (((y + 1 : ℕ) : ℝ)) - Real.log (y : ℝ)) := by
  have hsr : (0 : ℝ) < ((y + 1 : ℕ) : ℝ) := by positivity
  have hres : (0 : ℝ) ≤ resolution Z := Nat.cast_nonneg _
  have hgap := mul_le_mul_of_nonneg_left (log_succ_sub_log_lower y hy) hres
  have hresratio : (4 : ℝ) ≤ (resolution Z : ℝ) / (((y + 1 : ℕ) : ℝ)) := by
    apply (le_div_iff₀ hsr).2
    unfold resolution
    push_cast
    have : (y : ℝ) ≤ Z := by exact_mod_cast hyZ
    nlinarith
  have hfrac : (resolution Z : ℝ) * (1 / (((y + 1 : ℕ) : ℝ))) =
      (resolution Z : ℝ) / (((y + 1 : ℕ) : ℝ)) := by ring
  rw [hfrac] at hgap
  exact hresratio.trans hgap

/-- The two rounded labels differ from the scaled logarithm of the product
by less than two units. -/
theorem logLabel_sum_bounds (Z m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ((logLabel Z m + logLabel Z n : ℕ) : ℝ) ≤
        (resolution Z : ℝ) * Real.log ((m * n : ℕ) : ℝ) ∧
      (resolution Z : ℝ) * Real.log ((m * n : ℕ) : ℝ) <
        ((logLabel Z m + logLabel Z n : ℕ) : ℝ) + 2 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hres : (0 : ℝ) ≤ resolution Z := Nat.cast_nonneg _
  have hmlog : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg m
  have hnlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hml := Nat.floor_le (mul_nonneg hres hmlog)
  have hnl := Nat.floor_le (mul_nonneg hres hnlog)
  have hmu := Nat.lt_floor_add_one ((resolution Z : ℝ) * Real.log (m : ℝ))
  have hnu := Nat.lt_floor_add_one ((resolution Z : ℝ) * Real.log (n : ℝ))
  rw [Nat.cast_mul, Real.log_mul hm0 hn0]
  dsimp [logLabel] at *
  push_cast
  constructor <;> linarith

/-- The strict logarithmic cutoff exactly encodes a product inequality. -/
theorem product_le_iff_logCutoff (Z m n y : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hyZ : y ≤ Z) :
    m * n ≤ y ↔ logLabel Z m + logLabel Z n < logCutoff Z y := by
  let p := m * n
  let u := logLabel Z m + logLabel Z n
  let F := ⌊(resolution Z : ℝ) * Real.log (((y + 1 : ℕ) : ℝ))⌋₊
  have hp : 0 < p := Nat.mul_pos hm hn
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hres : (0 : ℝ) ≤ resolution Z := Nat.cast_nonneg _
  have hbounds : (u : ℝ) ≤ (resolution Z : ℝ) * Real.log (p : ℝ) ∧
      (resolution Z : ℝ) * Real.log (p : ℝ) < (u : ℝ) + 2 :=
    logLabel_sum_bounds Z m n hm hn
  have hFupper : (F : ℝ) ≤ (resolution Z : ℝ) * Real.log (((y + 1 : ℕ) : ℝ)) := by
    apply Nat.floor_le
    exact mul_nonneg hres (Real.log_natCast_nonneg (y + 1))
  have hFlower : (resolution Z : ℝ) * Real.log (((y + 1 : ℕ) : ℝ)) < (F : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  change p ≤ y ↔ u < F - 2
  constructor
  · intro hpy
    have hy : 0 < y := lt_of_lt_of_le hp hpy
    have hyr : (0 : ℝ) < y := by exact_mod_cast hy
    have hpyR : (p : ℝ) ≤ y := by exact_mod_cast hpy
    have hlog := Real.log_le_log hpr hpyR
    have hlog' := mul_le_mul_of_nonneg_left hlog hres
    have hgap := scaled_log_gap Z y hy hyZ
    rw [mul_sub] at hgap
    have hscaled_nonneg : 0 ≤ (resolution Z : ℝ) * Real.log (y : ℝ) :=
      mul_nonneg hres (Real.log_natCast_nonneg y)
    have hF2 : 2 ≤ F := by
      apply Nat.le_floor
      change (2 : ℝ) ≤ (resolution Z : ℝ) * Real.log (((y + 1 : ℕ) : ℝ))
      linarith
    have hFsub : ((F - 2 : ℕ) : ℝ) = (F : ℝ) - 2 := Nat.cast_sub hF2
    have hlt : (u : ℝ) < ((F - 2 : ℕ) : ℝ) := by rw [hFsub]; linarith
    exact_mod_cast hlt
  · intro hu
    by_contra hpy
    have hyp : y + 1 ≤ p := by omega
    have hsr : (0 : ℝ) < ((y + 1 : ℕ) : ℝ) := by positivity
    have hypR : (((y + 1 : ℕ) : ℝ)) ≤ p := by exact_mod_cast hyp
    have hlog := Real.log_le_log hsr hypR
    have hlog' := mul_le_mul_of_nonneg_left hlog hres
    have hF2 : 2 ≤ F := by omega
    have hFsub : ((F - 2 : ℕ) : ℝ) = (F : ℝ) - 2 := Nat.cast_sub hF2
    have huR : (u : ℝ) < ((F - 2 : ℕ) : ℝ) := by exact_mod_cast hu
    rw [hFsub] at huR
    linarith

/-- The sum of the two logarithmic labels is strictly below the polynomial
period whenever the product lies in the prescribed box. -/
theorem logLabel_sum_lt_period (Z m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hmn : m * n ≤ Z) : logLabel Z m + logLabel Z n < period Z := by
  have hp : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm hn
  have hlog := Real.log_le_sub_one_of_pos hp
  have hres : (0 : ℝ) ≤ resolution Z := Nat.cast_nonneg _
  have hscaled := mul_le_mul_of_nonneg_left hlog hres
  have hbound := (logLabel_sum_bounds Z m n hm hn).1
  push_cast at hbound
  have hmnR : (((m * n : ℕ) : ℝ)) ≤ Z := by exact_mod_cast hmn
  push_cast at hscaled hmnR
  have hltR : ((logLabel Z m + logLabel Z n : ℕ) : ℝ) < (period Z : ℝ) := by
    unfold period
    push_cast
    nlinarith
  exact_mod_cast hltR

/-- Every endpoint cutoff is at most the chosen finite period. -/
theorem logCutoff_le_period (Z y : ℕ) (hy : y ≤ Z) : logCutoff Z y ≤ period Z := by
  let F := ⌊(resolution Z : ℝ) * Real.log (((y + 1 : ℕ) : ℝ))⌋₊
  have hsr : (0 : ℝ) < ((y + 1 : ℕ) : ℝ) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hsr
  have hres : (0 : ℝ) ≤ resolution Z := Nat.cast_nonneg _
  have hscaled := mul_le_mul_of_nonneg_left hlog hres
  have hfloor : (F : ℝ) ≤ (resolution Z : ℝ) * Real.log (((y + 1 : ℕ) : ℝ)) :=
    Nat.floor_le (mul_nonneg hres (Real.log_natCast_nonneg (y + 1)))
  have hyR : (y : ℝ) ≤ Z := by exact_mod_cast hy
  have hle : (F : ℝ) ≤ (period Z : ℝ) := by
    unfold period
    push_cast at *
    nlinarith
  have hnat : F ≤ period Z := by exact_mod_cast hle
  exact (Nat.sub_le F 2).trans hnat

#print axioms log_succ_sub_log_lower
#print axioms scaled_log_gap
#print axioms logLabel_sum_bounds
#print axioms product_le_iff_logCutoff
#print axioms logLabel_sum_lt_period
#print axioms logCutoff_le_period

end GPY.LogProductEncoding
