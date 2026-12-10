import Submission.Proof.RetuneFinite
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-! The n^(1/2-1/568) endpoint, with an explicit O(n^(-1/4)) exception
and uniform o(S) high demand/coverage envelopes. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Retune713
open Finset SimpleGraph Filter
open scoped Classical Topology
universe u
attribute [local instance] Classical.propDecidable
noncomputable section

def highThreshold (n : ℕ) : ℝ := (n:ℝ)^(1/2-1/568:ℝ)
def highCap (D k : ℝ) (n : ℕ) : ℕ := ⌈(D/k)*(n:ℝ)^(2/568:ℝ)⌉₊
def highError (D σ₀ k : ℝ) (n : ℕ) : ℝ :=
  ((87/4:ℝ)/sigma σ₀)*(D/k+1)^71*(n:ℝ)^(-1/4:ℝ)

theorem highThreshold_pos {n : ℕ} (hn : 0 < n) : 0 < highThreshold n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

theorem high_degree_expression (D k : ℝ) {n : ℕ} (hn : 0 < n) :
    D*(n:ℝ)/(k*(highThreshold n)^2) = (D/k)*(n:ℝ)^(2/568:ℝ) := by
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hh : (highThreshold n)^2 = (n:ℝ)^(1-2/568:ℝ) := by
    rw [highThreshold,← Real.rpow_mul_natCast hnR.le]
    norm_num
  have hr : (n:ℝ)/(n:ℝ)^(1-2/568:ℝ) = (n:ℝ)^(2/568:ℝ) := by
    calc
      _ = (n:ℝ)^(1:ℝ)/(n:ℝ)^(1-2/568:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hnR]; norm_num
  rw [hh]
  calc
    _ = (D/k)*((n:ℝ)/(n:ℝ)^(1-2/568:ℝ)) := by ring
    _ = _ := by rw [hr]

/-- ceil and choose are estimated explicitly; 71*(2/568)=1/4. -/
theorem high_choose_bound (D k : ℝ) (hD : 0 < D) (hk : 0 < k)
    {n : ℕ} (hn : 1 ≤ n) :
    ((highCap D k n).choose 71:ℝ) ≤ (D/k+1)^71*(n:ℝ)^(1/4:ℝ) := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr : (1:ℝ) ≤ (n:ℝ)^(2/568:ℝ) := Real.one_le_rpow hnR (by norm_num)
  have hc : (highCap D k n:ℝ) ≤ (D/k+1)*(n:ℝ)^(2/568:ℝ) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (D/k)*(n:ℝ)^(2/568:ℝ) by positivity)
    change (highCap D k n:ℝ) < (D/k)*(n:ℝ)^(2/568:ℝ)+1 at h
    nlinarith only [h,hr]
  calc
    _ ≤ (highCap D k n:ℝ)^71 := by exact_mod_cast Nat.choose_le_pow (highCap D k n) 71
    _ ≤ ((D/k+1)*(n:ℝ)^(2/568:ℝ))^71 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 71
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      norm_num

theorem highError_nonneg (D σ₀ k : ℝ) (hD : 0 < D) (hσ : 0 < σ₀) (hk : 0 < k) (n : ℕ) :
    0 ≤ highError D σ₀ k n := by dsimp [highError,sigma]; positivity

theorem high_exception_bound (D σ₀ k : ℝ) (hD : 0 < D) (hσ : 0 < σ₀) (hk : 0 < k)
    {n : ℕ} (hn : 1 ≤ n) :
    (87/4:ℝ)*(n:ℝ)*((highCap D k n).choose 71:ℝ) ≤
      highError D σ₀ k n * (sigma σ₀*scale n) := by
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hσn : sigma σ₀ ≠ 0 := ne_of_gt (by dsimp [sigma]; positivity)
  have hid : (n:ℝ)^(1/4:ℝ) = (n:ℝ)^(-1/4:ℝ)*Real.sqrt (n:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hnR]
    norm_num
  calc
    _ ≤ (87/4:ℝ)*(n:ℝ)*((D/k+1)^71*(n:ℝ)^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_left (high_choose_bound D k hD hk hn) (by positivity)
    _ = _ := by
      rw [hid]
      let A := (D/k+1)^71
      change (87/4:ℝ)*(n:ℝ)*(A*((n:ℝ)^(-1/4:ℝ)*Real.sqrt (n:ℝ))) =
        ((87/4:ℝ)/sigma σ₀)*A*(n:ℝ)^(-1/4:ℝ)*(sigma σ₀*((n:ℝ)*Real.sqrt (n:ℝ)))
      field_simp

theorem highError_tendsto (D σ₀ k : ℝ) :
    Tendsto (highError D σ₀ k) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^(-1/4:ℝ)) atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop) using 1
    norm_num [Function.comp_def]
  change Tendsto (fun n : ℕ => (((87/4:ℝ)/sigma σ₀)*(D/k+1)^71)*(n:ℝ)^(-1/4:ℝ)) atTop (𝓝 0)
  simpa only [mul_zero] using h.const_mul (((87/4:ℝ)/sigma σ₀)*(D/k+1)^71)

end
end Retune713
