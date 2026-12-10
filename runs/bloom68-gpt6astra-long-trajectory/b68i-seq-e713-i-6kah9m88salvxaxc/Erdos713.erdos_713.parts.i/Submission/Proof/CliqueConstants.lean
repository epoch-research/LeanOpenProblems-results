import Submission.Proof.CliqueCounting
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound

/-! # Explicit constants, independent of the graph and its finite vertex type -/
set_option maxHeartbeats 0

open SzemerediRegularity
namespace SimpleGraph
namespace CliqueRemoval

/-- Clamp large error tolerances. This also makes the positive junk regime
`ε ≥ 1` uniform, rather than imposing a hidden `ε < 1` restriction. -/
noncomputable def accuracy (ε : ℝ) : ℝ := min ε 1

lemma accuracy_pos {ε : ℝ} (hε : 0 < ε) : 0 < accuracy ε := lt_min hε zero_lt_one
lemma accuracy_le (ε : ℝ) : accuracy ε ≤ ε := min_le_left _ _
lemma accuracy_le_one (ε : ℝ) : accuracy ε ≤ 1 := min_le_right _ _

/-- Small enough for BOTH the counting induction and the deletion charge. -/
noncomputable def regularityParameter (n : ℕ) (ε : ℝ) : ℝ :=
  min (accuracy ε / 8) ((accuracy ε / 8) ^ n / (2 * ((n : ℝ) + 1)))

lemma regularityParameter_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < regularityParameter n ε := by
  have := accuracy_pos hε
  unfold regularityParameter
  positivity

lemma regularityParameter_le (n : ℕ) (ε : ℝ) :
    regularityParameter n ε ≤ accuracy ε / 8 := min_le_left _ _

lemma regularityParameter_budget (n : ℕ) (ε : ℝ) :
    2 * ((n : ℝ) + 1) * regularityParameter n ε ≤ (accuracy ε / 8) ^ n := by
  exact (le_div_iff₀' (by positivity)).1 (min_le_right _ _)

lemma density_cutoff (n : ℕ) (ε : ℝ) :
    accuracy ε / 8 + regularityParameter n ε ≤ accuracy ε / 4 := by
  linarith [regularityParameter_le n ε]

noncomputable def minParts (ε : ℝ) : ℕ := ⌈4 / accuracy ε⌉₊

lemma minParts_pos {ε : ℝ} (hε : 0 < ε) : 0 < minParts ε := by
  have := accuracy_pos hε
  unfold minParts
  positivity

lemma le_minParts (ε : ℝ) : 4 / accuracy ε ≤ (minParts ε : ℝ) := Nat.le_ceil _

noncomputable def maxParts (n : ℕ) (ε : ℝ) : ℕ :=
  bound (regularityParameter n ε) (minParts ε)

lemma maxParts_pos (n : ℕ) (ε : ℝ) : 0 < maxParts n ε := bound_pos _ _

end CliqueRemoval

open CliqueRemoval

/-- An explicit, positive general clique removal constant. The first term
handles every order smaller than the regularity partition threshold; the second
is supplied by the general disjoint-cluster counting lemma. -/
noncomputable def cliqueRemovalBound (n : ℕ) (ε : ℝ) : ℝ :=
  min (2 * (minParts ε : ℝ) ^ n)⁻¹
    (cliqueCountingFactor (accuracy ε / 8) n / (2 * (maxParts n ε : ℝ)) ^ n)

lemma cliqueRemovalBound_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < cliqueRemovalBound n ε := by
  have hL : 0 < (minParts ε : ℝ) := Nat.cast_pos.2 (minParts_pos hε)
  have hM : 0 < (maxParts n ε : ℝ) := Nat.cast_pos.2 (maxParts_pos n ε)
  have hq : 0 < accuracy ε / 8 := by positivity [accuracy_pos hε]
  have hc := cliqueCountingFactor_pos hq n
  unfold cliqueRemovalBound
  positivity

lemma cliqueRemovalBound_mul_minParts_pow_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    cliqueRemovalBound n ε * (minParts ε : ℝ) ^ n < 1 := by
  have hL : 0 < (minParts ε : ℝ) := Nat.cast_pos.2 (minParts_pos hε)
  calc
    _ ≤ (2 * (minParts ε : ℝ) ^ n)⁻¹ * (minParts ε : ℝ) ^ n := by
      gcongr
      exact min_le_left _ _
    _ = (2 : ℝ)⁻¹ := by rw [mul_inv, inv_mul_cancel_right₀]; positivity
    _ < 1 := by norm_num

lemma cliqueRemovalBound_le (n : ℕ) (ε : ℝ) :
    cliqueRemovalBound n ε ≤
      cliqueCountingFactor (accuracy ε / 8) n / (2 * (maxParts n ε : ℝ)) ^ n :=
  min_le_right _ _

end SimpleGraph
