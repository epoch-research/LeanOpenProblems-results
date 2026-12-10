import Submission.FundedChart
import Submission.LocalRates

/-!
# Parameters of the infinite construction

The two charges below are imposed *before* the sequence of slots is picked.
The first makes the largest row multiplicity small on the logarithmic scale
used for probability estimates. The second pays for products of the local
structural costs over a union of two windows, using raw (not refined) labels.
-/

namespace Erdos66.Roll.Production

open WindowProduct

/-- Number of most significant digit slots left out of the active window. -/
abbrev reserve : ℕ := 4096

/-- Minimum number of slots per block. -/
abbrev floor : ℕ := 8192

noncomputable def extra (K : ℕ → ℕ) (r : ℕ) : ℝ :=
  max (Real.exp (((r : ℝ) * 2 ^ (maxWidth r + 1)) ^ 2))
    (Budget.structuralDelay (fun l => 2 * maxWidth l + 2)
      (fun l => 16 * (K l + 1) ^ 2 * (guardNat l) ^ 2) r : ℝ)

/-- A single choice of all slots at all precisions. -/
abbrev System := Funding.Chosen maxWidth guardNat rawTol extra floor

theorem exists_system (hs : FixedRawSupply) : Nonempty System :=
  Funding.choose_all hs maxWidth guardNat rawTol extra floor two_le_guardNat rawTol_pos

theorem width_ok (r : ℕ) : (r + 1) * r ≤ maxWidth r := by
  unfold maxWidth
  nlinarith

theorem root_paid (K : ℕ → ℕ) (r : ℕ) :
    Real.exp (((r : ℝ) * 2 ^ (maxWidth r + 1)) ^ 2) ≤ extra K r :=
  le_max_left ..

theorem structural_paid (K : ℕ → ℕ) (r : ℕ) :
    (Budget.structuralDelay (fun l => 2 * maxWidth l + 2)
      (fun l => 16 * (K l + 1) ^ 2 * (guardNat l) ^ 2) r : ℝ) ≤ extra K r :=
  le_max_right ..

end Erdos66.Roll.Production
