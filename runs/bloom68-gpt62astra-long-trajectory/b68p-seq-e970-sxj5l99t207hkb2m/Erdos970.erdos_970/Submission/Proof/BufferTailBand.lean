import Submission.Proof.EdgeDiscrete

/-! # The half-open tail band of a buffered square-root prefix

All cuts are real; only their prime prefixes are floored. The discrepancy is
that of two log-prime prefixes, not one error per row. No descent is used.
-/
namespace Erdos970.Research.Brun.Edge.Buffer.Tail
open Finset Real
noncomputable section

def cut (L H : ℝ) : ℝ := exp (L / 2 - H)

def primePrefix (L H : ℝ) : Finset ℕ := Nat.primesLE ⌊cut L H⌋₊

def band (L H D : ℝ) : Finset ℕ := primePrefix L D \ primePrefix L H

theorem cut_pos (L H : ℝ) : 0 < cut L H := exp_pos _

@[simp] theorem log_cut (L H : ℝ) : log (cut L H) = L / 2 - H := log_exp _

theorem cut_anti (L : ℝ) {D H : ℝ} (h : D ≤ H) : cut L H ≤ cut L D :=
  exp_le_exp.mpr (sub_le_sub_left h _)

theorem mem_band {L H D : ℝ} {p : ℕ} :
    p ∈ band L H D ↔ p.Prime ∧ cut L H < (p : ℝ) ∧ (p : ℝ) ≤ cut L D :=
  mem_primesLE_sdiff_floor

theorem mem_prefix_iff {L H : ℝ} {p : ℕ} :
    p ∈ primePrefix L H ↔ p.Prime ∧ (p : ℝ) ≤ cut L H := by
  rw [primePrefix, Nat.mem_primesLE, Nat.le_floor_iff (cut_pos L H).le, and_comm]

/-- Absolute discrepancy for the measure `∑ log(p)/p` on the whole band. -/
theorem band_mass {L H D : ℝ} (hcut : H ≤ L / 2) (hDH : D ≤ H) :
    |(∑ p ∈ band L H D, log p / (p : ℝ)) - (H - D)| ≤ 2 * primeLogBound := by
  have h₁ := prime_log_prefix_estimate (one_le_exp_iff.mpr (sub_nonneg.mpr hcut))
  have h₂ := prime_log_prefix_estimate (one_le_exp_iff.mpr (sub_nonneg.mpr (hDH.trans hcut)))
  rw [log_exp, abs_le] at h₁ h₂
  have hs : primePrefix L H ⊆ primePrefix L D := Nat.primesLE_mono (Nat.floor_mono (cut_anti L hDH))
  rw [band, sum_sdiff_eq_sub hs, abs_le]
  dsimp only [primePrefix, cut]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

/-- A single size threshold works even when the width varies with the length. -/
theorem eight_width_le {L H : ℝ} (hL : 64 ≤ L) (hsq : H ^ 2 ≤ L) : 8 * H ≤ L := by
  nlinarith only [sq_nonneg (H - 8), hsq, hL]

/-- Both the individualized level at `y = p` and the common far level at
`y = cut L D` fit the *original* prefix. No assumption `y ≤ T` is needed. -/
theorem sqrt_row_room {T H y : ℝ} (hT : 0 < T) (hL : 64 ≤ log T) (hsq : H ^ 2 ≤ log T)
    (hy : cut (log T) H ≤ y) : sqrt (T / y) ≤ cut (log T) H := by
  have hy₀ := (cut_pos _ _).trans_le hy
  have hylog := log_le_log (cut_pos _ _) hy
  rw [log_cut] at hylog
  apply (log_le_log_iff (sqrt_pos.mpr (div_pos hT hy₀)) (cut_pos _ _)).mp
  rw [log_sqrt (div_nonneg hT.le hy₀.le), log_div hT.ne' hy₀.ne', log_cut]
  linarith only [eight_width_le hL hsq, hL, hylog]

end
end Erdos970.Research.Brun.Edge.Buffer.Tail
