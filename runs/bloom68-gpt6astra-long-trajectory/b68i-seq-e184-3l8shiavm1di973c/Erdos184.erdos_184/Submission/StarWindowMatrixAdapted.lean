import Submission.StarWindowMatrixCentering
import Submission.StarWindowMatrixRecurrence

/-!
# Finite adapted matrix sums

The next-outcome law may be an arbitrary function of the whole preceding
finite history. The law on histories is constructed from actual nonnegative
normalized weights, and its expectation tower is proved by finite sums.
No independence assumption or pre-supplied moment recurrence is used.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0

open scoped BigOperators Classical
open Matrix FiniteLaw
noncomputable section
namespace StarWindowMatrix

variable {ι Ω H : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype H]

/-- Finite histories over a fixed finite outcome alphabet. -/
abbrev History (Ω : Type*) (n : ℕ) := Fin n → Ω

/-- The actual joint law of a past state and a next outcome, with a past-dependent kernel. -/
def historyPairLaw (μ : Distribution H) (K : H → Distribution Ω) : Distribution (H × Ω) where
  weight p := μ.weight p.1 * (K p.1).weight p.2
  nonneg p := mul_nonneg (μ.nonneg p.1) ((K p.1).nonneg p.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Distribution.total, mul_one]

lemma historyPairLaw_expectation (μ : Distribution H) (K : H → Distribution Ω)
    (f : H × Ω → ℝ) :
    (historyPairLaw μ K).expectation f =
      μ.expectation (fun h => (K h).expectation (fun ω => f (h, ω))) := by
  simp only [Distribution.expectation, historyPairLaw, Fintype.sum_prod_type,
    Finset.mul_sum, mul_assoc]

/-- Constructed law of a finite complete history. Only finitely many kernel levels are used. -/
def historyLaw (K : (n : ℕ) → History Ω n → Distribution Ω) :
    (n : ℕ) → Distribution (History Ω n)
  | 0 => Distribution.pointMass Fin.elim0
  | n + 1 => (historyPairLaw (historyLaw K n) (K n)).map
      (fun p => Fin.snoc p.1 p.2)

/-- Exact finite conditional-expectation identity (the tower for this constructed law). -/
lemma historyLaw_expectation_succ (K : (n : ℕ) → History Ω n → Distribution Ω)
    (n : ℕ) (f : History Ω (n + 1) → ℝ) :
    (historyLaw K (n + 1)).expectation f =
      (historyLaw K n).expectation (fun h => (K n h).expectation (fun ω => f (Fin.snoc h ω))) := by
  rw [historyLaw, Distribution.expectation_map, historyPairLaw_expectation]

/-- The running sum, evaluated on its actual finite history. -/
def partialSum (Y : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ) :
    (n : ℕ) → History Ω n → Matrix ι ι ℝ
  | 0, _ => 0
  | n + 1, h => partialSum Y n (Fin.init h) + Y n (Fin.init h) (h (Fin.last n))

@[simp] lemma partialSum_zero (Y : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (h : History Ω 0) : partialSum Y 0 h = 0 := rfl

@[simp] lemma partialSum_snoc (Y : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (n : ℕ) (h : History Ω n) (ω : Ω) :
    partialSum Y (n + 1) (Fin.snoc h ω) = partialSum Y n h + Y n h ω := by
  simp only [partialSum, Fin.init_snoc, Fin.snoc_last]

lemma partialSum_hermitian (Y : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ) (n : ℕ)
    (hY : ∀ j < n, ∀ h ω, (Y j h ω).IsHermitian) (h : History Ω n) :
    (partialSum Y n h).IsHermitian := by
  induction n with
  | zero => exact Matrix.isHermitian_zero
  | succ n ih =>
    exact (ih (fun j hj => hY j (Nat.lt_trans hj (Nat.lt_succ_self n))) (Fin.init h)).add
      (hY n (Nat.lt_succ_self n) (Fin.init h) (h (Fin.last n)))

/-- Actual trace moment under the constructed history law. -/
def traceMoment (K : (n : ℕ) → History Ω n → Distribution Ω)
    (Y : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ) (k n : ℕ) : ℝ :=
  (historyLaw K n).expectation (fun h => (partialSum Y n h ^ k).trace)

lemma traceMoment_zero (K : (n : ℕ) → History Ω n → Distribution Ω)
    (Y : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ) {k : ℕ} (hk : k ≠ 0) :
    traceMoment K Y k 0 = 0 := by
  simp only [traceMoment, partialSum_zero, zero_pow hk, Matrix.trace_zero, expect_const]

lemma traceMoment_succ (K : (n : ℕ) → History Ω n → Distribution Ω)
    (Y : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ) (k n : ℕ) :
    traceMoment K Y k (n + 1) = (historyLaw K n).expectation
      (fun h => (K n h).expectation (fun ω => ((partialSum Y n h + Y n h ω) ^ k).trace)) := by
  simp only [traceMoment, historyLaw_expectation_succ, partialSum_snoc]

/-- All moment recurrences follow from the local conditional inputs. -/
theorem traceMoment_recurrences
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (Y : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    {R v : ℝ} (n : ℕ)
    (hPast : ∀ h, (partialSum Y n h).IsHermitian)
    (hStep : ∀ h, IncrementControl (K n h) (Y n h) R v) :
    (traceMoment K Y 2 (n + 1) ≤ traceMoment K Y 2 n + (Fintype.card ι : ℝ) * v) ∧
    (traceMoment K Y 4 (n + 1) ≤ traceMoment K Y 4 n +
      8 * v * traceMoment K Y 2 n + 3 * R ^ 2 * v * (Fintype.card ι : ℝ)) ∧
    (traceMoment K Y 6 (n + 1) ≤ traceMoment K Y 6 n +
      25 * v * traceMoment K Y 4 n + 28 * R ^ 2 * v * traceMoment K Y 2 n +
        4 * R ^ 4 * v * (Fintype.card ι : ℝ)) := by
  have h2 := expect_mono (historyLaw K n) fun h =>
    one_step_second (K n h) (partialSum Y n h) (Y n h)
      (hStep h).centered (hStep h).variance
  have h4 := expect_mono (historyLaw K n) fun h =>
    one_step_fourth (K n h) (hPast h) (Y n h) (hStep h).hermitian
      (hStep h).centered (hStep h).square (hStep h).variance
  have h6 := expect_mono (historyLaw K n) fun h =>
    one_step_sixth (K n h) (hPast h) (Y n h) (hStep h).hermitian
      (hStep h).centered (hStep h).square (hStep h).variance
  simp only [expect_add, expect_mul, expect_const] at h2 h4 h6
  exact ⟨by rw [traceMoment_succ]; exact h2,
    by rw [traceMoment_succ]; exact h4,
    by rw [traceMoment_succ]; exact h6⟩

/-- Complete finite adapted second, fourth and sixth moment theorem.
All hypotheses are restricted to times strictly before the requested horizon. -/
theorem adapted_trace_moments
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (Y : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (R : ℝ) (v : ℕ → ℝ) (n : ℕ) (hv : ∀ j < n, 0 ≤ v j)
    (hStep : ∀ j < n, ∀ h, IncrementControl (K j h) (Y j h) R (v j)) :
    (traceMoment K Y 2 n ≤ (Fintype.card ι : ℝ) * varianceSum v n) ∧
    (traceMoment K Y 4 n ≤ (Fintype.card ι : ℝ) *
      (4 * varianceSum v n ^ 2 + 3 * R ^ 2 * varianceSum v n)) ∧
    (traceMoment K Y 6 n ≤ (Fintype.card ι : ℝ) *
      ((100 / 3 : ℝ) * varianceSum v n ^ 3 +
        (103 / 2 : ℝ) * R ^ 2 * varianceSum v n ^ 2 + 4 * R ^ 4 * varianceSum v n)) := by
  have hrec j (hj : j < n) := traceMoment_recurrences K Y j
    (fun h => partialSum_hermitian Y j
      (fun k hk h ω => (hStep k (Nat.lt_trans hk hj) h).hermitian ω) h)
    (hStep j hj)
  apply scalar_moment_recurrence (traceMoment K Y 2) (traceMoment K Y 4)
    (traceMoment K Y 6) v (Fintype.card ι : ℝ) R (Nat.cast_nonneg _) n hv
  · exact le_of_eq (traceMoment_zero K Y (by decide))
  · exact le_of_eq (traceMoment_zero K Y (by decide))
  · exact le_of_eq (traceMoment_zero K Y (by decide))
  · exact fun j hj => (hrec j hj).1
  · exact fun j hj => (hrec j hj).2.1
  · exact fun j hj => (hrec j hj).2.2

/-- The requested rounded sixth-moment estimate for a genuinely adapted sequence. -/
theorem adapted_sixth_moment
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (Y : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (R : ℝ) (v : ℕ → ℝ) (n : ℕ) (hv : ∀ j < n, 0 ≤ v j)
    (hStep : ∀ j < n, ∀ h, IncrementControl (K j h) (Y j h) R (v j)) :
    traceMoment K Y 6 n ≤ (Fintype.card ι : ℝ) *
      (40 * varianceSum v n ^ 3 + 60 * R ^ 2 * varianceSum v n ^ 2 +
        4 * R ^ 4 * varianceSum v n) :=
  ((adapted_trace_moments K Y R v n hv hStep).2.2).trans
    (sixth_envelope_round (Nat.cast_nonneg _) (varianceSum_nonneg v n hv))

end StarWindowMatrix
