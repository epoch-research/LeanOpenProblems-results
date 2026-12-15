import Submission.GPY.PrimeAsymptoticReduction

/-!
# From a standard power-level maximal BV statement to the GPY form

We formalize the elementary change of scale and absorption of the BV
constant.  `PowerLevelEndpointBV` is the standard maximal
Bombieri–Vinogradov proposition restricted to fixed powers strictly below one
half; `GPY.UnconditionalDistribution` proves it later.  This file proves that it implies the
concrete `GPYMaxBV` hypothesis used in the prime-moment error bounds.
-/

open Filter Real Finset
open scoped Topology BigOperators

namespace GPY.BVStandard

open GPY.Bridge GPY.BVEndpoint GPY.ScaleBounds GPY.BVQuantitative
open GPY.PrimeAsymptoticReduction

/-- Maximal BV proposition: any fixed level `T^α`, `α<1/2`,
has arbitrarily large logarithmic savings, with a constant allowed to depend
on `α` and the saving exponent. -/
def PowerLevelEndpointBV : Prop :=
  ∀ (α : ℝ), 0 < α → α < 1 / 2 → ∀ B : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
      (∑ q ∈ Finset.Icc 1 ⌊(T : ℝ) ^ α⌋₊, endpointMax T q) ≤
        C * (T : ℝ) / logScale T ^ B

/-- The squared floored GPY level is inside the power-level BV range at
endpoint `3X`. -/
theorem level_sq_le_endpoint_level (δ : ℝ) (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (X : ℕ) (hX : 1 ≤ X) :
    level δ X ^ 2 ≤ ⌊((3 * X : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - δ)⌋₊ := by
  let α : ℝ := (1 / 4 : ℝ) - δ
  let β : ℝ := (1 / 2 : ℝ) - δ
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hα : 0 < α := by dsimp [α]; linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hf : (level δ X : ℝ) ≤ (X : ℝ) ^ α :=
    Nat.floor_le (Real.rpow_nonneg hX0 α)
  have hs : ((level δ X : ℝ) ^ 2) ≤ ((X : ℝ) ^ α) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2
  have hpow : ((X : ℝ) ^ α) ^ (2 : ℕ) = (X : ℝ) ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]
    congr 1
    ring
  have hexp : (X : ℝ) ^ (2 * α) ≤ (X : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp [α, β]; linarith)
  have hbase : (X : ℝ) ^ β ≤ ((3 * X : ℕ) : ℝ) ^ β := by
    apply Real.rpow_le_rpow hX0 _ hβ.le
    push_cast
    nlinarith
  apply Nat.le_floor
  simpa only [Nat.cast_pow] using (hs.trans_eq hpow).trans (hexp.trans hbase)

/-- Enlarging the endpoint from `X` to `3X` only increases the logarithmic
scale. -/
theorem logScale_le_three (X : ℕ) (hX : 1 ≤ X) : logScale X ≤ logScale (3 * X) := by
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hle : (X : ℝ) ≤ ((3 * X : ℕ) : ℝ) := by push_cast; nlinarith
  have h := Real.log_le_log hXp hle
  dsimp [logScale]
  linarith

/-- The power-level maximal BV proposition implies the specialized GPY
endpoint bound, after using one extra logarithmic saving to absorb `3C`. -/
theorem gpyMaxBV_of_powerLevelEndpointBV (hBV : PowerLevelEndpointBV) : GPYMaxBV := by
  intro δ hδ hδq B
  let α : ℝ := (1 / 2 : ℝ) - δ
  have hα : 0 < α := by dsimp [α]; linarith
  have hαq : α < 1 / 2 := by dsimp [α]; linarith
  obtain ⟨C, hC, hbound⟩ := hBV α hα hαq (B + 1)
  have hthree : Tendsto (fun X : ℕ => 3 * X) atTop atTop := by
    apply tendsto_atTop_mono (fun X : ℕ => show X ≤ 3 * X by omega)
    exact tendsto_id
  have hbound3 := hthree.eventually hbound
  have hlarge := tendsto_logScale_atTop.eventually_ge_atTop (3 * C)
  filter_upwards [eventually_ge_atTop 1, hbound3, hlarge] with X hX hB hlargeX
  let L := logScale X
  let M := logScale (3 * X)
  let Q := level δ X ^ 2
  let V := ⌊((3 * X : ℕ) : ℝ) ^ α⌋₊
  have hQ : Q ≤ V := level_sq_le_endpoint_level δ hδ hδq X hX
  have hsum : (∑ q ∈ Finset.Icc 1 Q, endpointMax (3 * X) q) ≤
      ∑ q ∈ Finset.Icc 1 V, endpointMax (3 * X) q := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hQ)
    intro q hq hnot
    exact endpointMax_nonneg (3 * X) q
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hLp : 0 < L := by have := logScale_ge_one X; dsimp [L]; linarith
  have hLM : L ≤ M := logScale_le_three X hX
  have hpow : L ^ (B + 1) ≤ M ^ (B + 1) := pow_le_pow_left₀ hLp.le hLM _
  have hnum : 0 ≤ C * ((3 * X : ℕ) : ℝ) := by positivity
  have hden : 0 < L ^ (B + 1) := pow_pos hLp _
  have hdenbound : C * ((3 * X : ℕ) : ℝ) / M ^ (B + 1) ≤
      C * ((3 * X : ℕ) : ℝ) / L ^ (B + 1) :=
    div_le_div_of_nonneg_left hnum hden hpow
  have habsorb : C * ((3 * X : ℕ) : ℝ) / L ^ (B + 1) ≤ (X : ℝ) / L ^ B := by
    rw [pow_succ]
    apply (div_le_div_iff₀ (mul_pos (pow_pos hLp B) hLp) (pow_pos hLp B)).2
    push_cast
    have hm := mul_le_mul_of_nonneg_right hlargeX (show (0 : ℝ) ≤ (X : ℝ) * L ^ B by positivity)
    nlinarith
  change (∑ q ∈ Finset.Icc 1 Q, endpointMax (3 * X) q) ≤ (X : ℝ) / L ^ B
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 V, endpointMax (3 * X) q := hsum
    _ ≤ C * ((3 * X : ℕ) : ℝ) / M ^ (B + 1) := hB
    _ ≤ C * ((3 * X : ℕ) : ℝ) / L ^ (B + 1) := hdenbound
    _ ≤ (X : ℝ) / L ^ B := habsorb

#print axioms level_sq_le_endpoint_level
#print axioms logScale_le_three
#print axioms gpyMaxBV_of_powerLevelEndpointBV

end GPY.BVStandard
