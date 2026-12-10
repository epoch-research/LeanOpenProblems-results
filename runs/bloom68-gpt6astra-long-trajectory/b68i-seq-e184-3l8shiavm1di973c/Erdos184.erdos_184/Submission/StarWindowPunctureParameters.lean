import Submission.StarWindowPuncture

/-!
# The exact fixed reservoir probability and the repaired local numeric gate

The probability is exactly `1 - 2^(-1/256)`. Its elementary bounds and
256-fold survival identity are proved here; no composition of graph punctures
is claimed. The local M6 allowance uses the REQUIRED spectral tolerance xi/4.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
open StarWindow StarWindowMask StarWindowBernoulli FiniteLaw
noncomputable section
namespace StarWindowPuncture

/-- The fixed small-puncture probability that produces half survival in 256 rounds. -/
def reservoirXi : ℝ := 1 - (2 : ℝ) ^ (-(1 : ℝ) / 256)

lemma reservoir_survival_pos : 0 < 1 - reservoirXi := by
  simpa only [reservoirXi, sub_sub_cancel] using
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(1 : ℝ) / 256)

lemma reservoir_survival_pow : (1 - reservoirXi) ^ 256 = (1 / 2 : ℝ) := by
  rw [reservoirXi, sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma reservoirXi_pos : 0 < reservoirXi := by
  have h := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (-(1 : ℝ) / 256) < 0)
  unfold reservoirXi
  linarith

/-- Exact elementary bounds; no floating-point estimate of the probability is used. -/
theorem reservoirXi_bounds : (1 / 1024 : ℝ) < reservoirXi ∧ reservoirXi < 1 / 256 := by
  have hp := reservoir_survival_pos
  have he := reservoir_survival_pow
  constructor
  · by_contra hn
    have hle : (1023 / 1024 : ℝ) ≤ 1 - reservoirXi := by linarith
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1023 / 1024) hle 256
    rw [he] at hpow
    norm_num at hpow
  · by_contra hn
    have hle : 1 - reservoirXi ≤ (255 / 256 : ℝ) := by linarith
    have hpow := pow_le_pow_left₀ hp.le hle 256
    rw [he] at hpow
    norm_num at hpow

lemma reservoirXi_le_one : reservoirXi ≤ 1 := by linarith [reservoirXi_bounds.2]

/-- The repaired local gate is a concrete inequality in original N,g only. -/
def reservoirMatrixGate (N g : ℝ) : Prop :=
  512 * N * Psi N (6 * (2 ^ 14 : ℝ) / g) (reservoirXi / 4) < 1 / 16

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Specialization at the exact once-fixed reservoir probability. -/
theorem fixed_reservoir_puncture_failure
    (hconn : G.Connected) {d gamma s : ℝ} (hd : 0 < d) (hgamma : 0 < gamma)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ)) (hgap : HasGap G gamma)
    (hs : 0 ≤ s) (hscalar : s / d ≤ reservoirXi / 256) :
    (sample (fun _ : V => reservoirXi) (fun _ => reservoirXi_pos.le)
      (fun _ => reservoirXi_le_one)).prob (fun x => ¬ (
      MaskControl G (selected x) ((9 / 4) * reservoirXi) ((2 + 1 / 256) * reservoirXi) ∧
      Good G (selected x) ((1 - 13 * reservoirXi) * gamma) (1 - 13 * reservoirXi))) ≤
      (Fintype.card V : ℝ) * Psi (Fintype.card V) (2 / gamma + 4 / d) (reservoirXi / 4) +
        (Fintype.card V : ℝ) * Real.exp (-s) :=
  reservoir_puncture_failure G hconn hd hgamma hdegree hgap reservoirXi_pos reservoirXi_bounds.2 hs hscalar

/-- Per-stage numeric accounting ready for the reservoir owner's first-failure
union. This theorem does not claim 256 graph-stage composition. -/
theorem fixed_reservoir_local_budget
    (hconn : G.Connected) {N g s : ℝ} (hg : 0 < g)
    (horder : (Fintype.card V : ℝ) ≤ N)
    (hdegree : ∀ v, g / (2 ^ 14 : ℝ) ≤ (G.degree v : ℝ))
    (hgap : HasGap G (g / (2 ^ 14 : ℝ)))
    (hs : 0 ≤ s) (hscalar : s / (g / (2 ^ 14 : ℝ)) ≤ reservoirXi / 256)
    (hM6 : reservoirMatrixGate N g) (hrows : 512 * N * Real.exp (-s) ≤ 1 / 16) :
    512 * (sample (fun _ : V => reservoirXi) (fun _ => reservoirXi_pos.le)
      (fun _ => reservoirXi_le_one)).prob (fun x => ¬ (
      MaskControl G (selected x) ((9 / 4) * reservoirXi) ((2 + 1 / 256) * reservoirXi) ∧
      Good G (selected x) ((1 - 13 * reservoirXi) * (g / (2 ^ 14 : ℝ))) (1 - 13 * reservoirXi))) <
        1 / 8 := by
  have ht := reservoir_puncture_failure_uniform G hconn hg horder hdegree hgap
    reservoirXi_pos reservoirXi_bounds.2 hs hscalar
  unfold reservoirMatrixGate at hM6
  linarith

end StarWindowPuncture
