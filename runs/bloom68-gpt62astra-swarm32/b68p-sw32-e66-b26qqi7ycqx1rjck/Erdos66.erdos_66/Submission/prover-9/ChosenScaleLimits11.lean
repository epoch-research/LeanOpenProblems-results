import Submission.ChosenScalar11
import Submission.ScheduleBudget11

/-! # The chosen root charge implies the near-stage entropy and sparsity limits -/

open Filter
open scoped Topology

namespace Erdos66.Roll.Funding.Chosen

variable {D guard : ℕ → ℕ} {err : ℕ → ℝ} {extra : (ℕ → ℕ) → ℕ → ℝ} {floor : ℕ}
variable (a : Chosen D guard err extra floor)

/-- The two entropy scales and the real edge cap are those of the same chosen chart. -/
theorem scalarScales (C : ℕ)
    (h : ∀ r : ℕ, Real.exp (((r : ℝ)*2^(D r+1))^2) ≤ extra a.K r) :
    ScheduleBudget.Scales (fun k => Real.log ((a.chart C).place k)) a.w
      (fun k => (a.level k : ℝ)) (fun k => (2:ℝ)^(D (a.level k)+1)) := by
  apply ScheduleBudget.scales_of_log_slow (c := 1) (A := 44) (B := 1) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [a.stage_count_le_rpow_scale C (ε:=1) zero_lt_one, a.rootBound C h,
    a.cal.tendsto_block.eventually_ge_atTop 1] with k hk hroot hb
  exact ⟨by simpa using hk, a.w_pos k, one_le_pow₀ (by norm_num), (a.log_place_bounds C hb).2,
    by simpa using hroot⟩

/-- Any degree/probability product having the coarse exponential gap absorbs every fixed tilt. -/
theorem sparse_tilt_vanish (C : ℕ)
    (h : ∀ r : ℕ, Real.exp (((r : ℝ)*2^(D r+1))^2) ≤ extra a.K r)
    {dp : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hdp : ∀ᶠ k : ℕ in atTop, 0 ≤ dp k ∧ dp k ≤ Real.exp (-ρ * a.w k)) (A : ℝ) :
    Tendsto (fun k => dp k * Real.exp (A * 2^(D (a.level k)+1))) atTop (𝓝 0) :=
  (a.scalarScales C h).vanish hρ hdp A

end Erdos66.Roll.Funding.Chosen
