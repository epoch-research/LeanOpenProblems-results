import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Submission.Proof.SiegelJoin26

/-!
# Numeric cutoff budget for the positive sieve

The cutoff `b = ⌊x ^ 0.001⌋₊` depends only on `x`. The slack in the log
exponent (`1 - 2 * 0.49 = 0.02`) pays for every `q ≤ (log x) ^ K`, while
`256 * 0.001 + 0.5 ≤ 0.85` ensures sufficient depth for every such `q`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.ShelfBudget30

open Asymptotics Filter Real

private theorem eventually_le_rpow {f : ℝ → ℝ} {a c : ℝ}
    (hf : f =o[atTop] fun t : ℝ ↦ t ^ a) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, f t ≤ c * t ^ a := by
  filter_upwards [hf.bound hc, eventually_ge_atTop (0 : ℝ)] with t ht ht₀
  exact (le_norm_self _).trans (by simpa only [norm_of_nonneg (rpow_nonneg ht₀ a)] using ht)

private theorem log_cost (K : ℕ) : ∀ᶠ t : ℝ in atTop,
    1 + ((K : ℝ) / log 2) * log t ≤ 0.001 * t ^ (0.02 : ℝ) := by
  have h₁ : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] fun t : ℝ ↦ t ^ (0.02 : ℝ) :=
    (isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto (tendsto_rpow_atTop (by norm_num))
  have h₂ := (isLittleO_log_rpow_atTop (r := 0.02) (by norm_num)).const_mul_left
    ((K : ℝ) / log 2)
  exact eventually_le_rpow (h₁.add h₂) (by norm_num)

/-- A single cutoff pays the logarithmic cost for all admissible moduli and
has sieve depth `256` throughout the indicated range of lengths. -/
theorem budget (K : ℕ) : ∀ᶠ x : ℕ in Filter.atTop,
    0 < Real.log (x : ℝ) ∧ ∃ b : ℕ, 2 ≤ b ∧ ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ (Real.log (x : ℝ)) ^ K →
      (1 + Real.log (q : ℝ) / Real.log 2) * (Real.log (x : ℝ)) ^ (2 * (0.49 : ℝ)) ≤
        Real.log ((b + 1 : ℕ) : ℝ) ∧
      ∀ h : ℕ, (x : ℝ) ^ (0.85 : ℝ) ≤ (h : ℝ) →
        q ≤ h ∧ (b : ℝ) ^ 256 ≤ (h : ℝ) / q := by
  have hpoly : ∀ᶠ t : ℝ in atTop, log t ^ K ≤ t ^ (0.5 : ℝ) := by
    simpa only [Real.rpow_natCast, one_mul] using
      eventually_le_rpow (isLittleO_log_rpow_rpow_atTop (K : ℝ) (s := 0.5) (by norm_num))
        (zero_lt_one : (0 : ℝ) < 1)
  have hcut := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).eventually_ge_atTop 2
  filter_upwards [(eventually_gt_atTop (1 : ℝ)).natCast_atTop, hpoly.natCast_atTop,
    (tendsto_log_atTop.eventually (log_cost K)).natCast_atTop, hcut.natCast_atTop]
    with x hx hpolyx hcostx hcutx
  have hx₀ : 0 < (x : ℝ) := zero_lt_one.trans hx
  have hL : 0 < log (x : ℝ) := log_pos hx
  let b : ℕ := ⌊(x : ℝ) ^ (0.001 : ℝ)⌋₊
  refine ⟨hL, b, Nat.le_floor (by exact_mod_cast hcutx), ?_⟩
  intro q hq hqL
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq
  constructor
  · have hqlog := log_le_log hq₀ hqL
    rw [log_pow] at hqlog
    have hcost : 1 + log (q : ℝ) / log 2 ≤ 0.001 * log (x : ℝ) ^ (0.02 : ℝ) := calc
      _ ≤ 1 + ((K : ℝ) * log (log (x : ℝ))) / log 2 := by gcongr
      _ = 1 + ((K : ℝ) / log 2) * log (log (x : ℝ)) := by ring
      _ ≤ _ := hcostx
    calc
      _ ≤ (0.001 * log (x : ℝ) ^ (0.02 : ℝ)) * log (x : ℝ) ^ (2 * (0.49 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcost (rpow_nonneg hL.le _)
      _ = 0.001 * log (x : ℝ) := by rw [mul_assoc, ← rpow_add hL]; norm_num
      _ = log ((x : ℝ) ^ (0.001 : ℝ)) := (log_rpow hx₀ _).symm
      _ ≤ log ((b + 1 : ℕ) : ℝ) :=
        log_le_log (rpow_pos_of_pos hx₀ _) (Nat.lt_succ_floor _).le
  · intro h hh
    have hqhalf : (q : ℝ) ≤ (x : ℝ) ^ (0.5 : ℝ) := hqL.trans hpolyx
    have hqh : (q : ℝ) ≤ (h : ℝ) :=
      (hqhalf.trans (rpow_le_rpow_of_exponent_le hx.le (by norm_num : (0.5 : ℝ) ≤ 0.85))).trans hh
    refine ⟨by exact_mod_cast hqh, (le_div_iff₀ hq₀).mpr ?_⟩
    have hb : (b : ℝ) ≤ (x : ℝ) ^ (0.001 : ℝ) := Nat.floor_le (rpow_nonneg hx₀.le _)
    calc
      (b : ℝ) ^ 256 * q ≤ ((x : ℝ) ^ (0.001 : ℝ)) ^ 256 * (x : ℝ) ^ (0.5 : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg b) hb _) hqhalf hq₀.le (by positivity)
      _ = (x : ℝ) ^ ((0.001 : ℝ) * (256 : ℕ) + 0.5) := by
        rw [rpow_add hx₀, rpow_mul_natCast hx₀.le]
      _ ≤ (x : ℝ) ^ (0.85 : ℝ) := rpow_le_rpow_of_exponent_le hx.le (by norm_num)
      _ ≤ _ := hh

end Erdos970.ShelfBudget30
