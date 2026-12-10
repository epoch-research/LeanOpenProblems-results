import Submission.StarWindowMaskTail
import Submission.StarWindowFiniteKernelProbability

/-!
# Inclusive whole-color stopping in one unchanged matrix gauge

The active test looks ONLY at the preceding accumulated matrix. The entire
next PSD color increment is included, even if it is the first crossing.
All later increments are zero. A sixth-moment bound on this stopped sum
therefore excludes every crossing and yields a complete visit. The theorem
selects one successful history; it asserts no postselection marginals.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open Matrix FiniteLaw StarWindowMatrix StarWindowMask
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSweep
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- No truncation or inspection of the current color is performed. -/
def stoppedSum (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ) (barrier : Matrix ι ι ℝ) :
    (n : ℕ) → History Ω n → Matrix ι ι ℝ
  | 0, _ => 0
  | n + 1, h =>
    let S := stoppedSum X barrier n (Fin.init h)
    S + if Loewner S barrier then X n (Fin.init h) (h (Fin.last n)) else 0

def stoppedIncrement (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ) (barrier : Matrix ι ι ℝ)
    (n : ℕ) (h : History Ω n) (ω : Ω) : Matrix ι ι ℝ :=
  if Loewner (stoppedSum X barrier n h) barrier then X n h ω else 0

lemma stoppedSum_partialSum (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (barrier : Matrix ι ι ℝ) (n : ℕ) (h : History Ω n) :
    partialSum (stoppedIncrement X barrier) n h = stoppedSum X barrier n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [partialSum, stoppedSum, stoppedIncrement, ih]

lemma whole_color_included (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (barrier : Matrix ι ι ℝ) (n : ℕ) (h : History Ω n) (ω : Ω)
    (hlegal : Loewner (stoppedSum X barrier n h) barrier) :
    stoppedSum X barrier (n + 1) (Fin.snoc h ω) = stoppedSum X barrier n h + X n h ω := by
  simp only [stoppedSum, Fin.init_snoc, Fin.snoc_last, if_pos hlegal]

lemma after_crossing_zero (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (barrier : Matrix ι ι ℝ) (n : ℕ) (h : History Ω n)
    (hcross : ¬Loewner (stoppedSum X barrier n h) barrier) (ω : Ω) :
    stoppedIncrement X barrier n h ω = 0 := if_neg hcross

/-- Every one of the n whole draws began legally. This does not test a future
outcome and is not conditioning the law on a favorable crossing event. -/
def CompleteVisit (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ) (barrier : Matrix ι ι ℝ) :
    (n : ℕ) → History Ω n → Prop
  | 0, _ => True
  | n + 1, h => CompleteVisit X barrier n (Fin.init h) ∧
      Loewner (stoppedSum X barrier n (Fin.init h)) barrier

lemma stopped_psd (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (barrier : Matrix ι ι ℝ) (n : ℕ)
    (hX : ∀ j < n, ∀ h, Loewner (stoppedSum X barrier j h) barrier → ∀ ω, (X j h ω).PosSemidef) :
    ∀ j < n, ∀ h ω, (stoppedIncrement X barrier j h ω).PosSemidef := by
  intro j hj h ω
  unfold stoppedIncrement
  split_ifs with hh
  · exact hX j hj h hh ω
  · exact Matrix.PosSemidef.zero

/-- The stopped sum is PSD-monotone, so a crossing can never disappear. -/
lemma stoppedSum_prev_le (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (barrier : Matrix ι ι ℝ) (n : ℕ) (h : History Ω (n + 1))
    (hX : Loewner (stoppedSum X barrier n (Fin.init h)) barrier →
      (X n (Fin.init h) (h (Fin.last n))).PosSemidef) :
    Loewner (stoppedSum X barrier n (Fin.init h)) (stoppedSum X barrier (n + 1) h) := by
  change (stoppedSum X barrier n (Fin.init h) +
    (if Loewner (stoppedSum X barrier n (Fin.init h)) barrier then X n (Fin.init h) (h (Fin.last n)) else 0) -
      stoppedSum X barrier n (Fin.init h)).PosSemidef
  rw [add_sub_cancel_left]
  split_ifs with hh
  · exact hX hh
  · exact Matrix.PosSemidef.zero

/-- A bound on the FINAL inclusive stopped sum rules out every crossing. -/
theorem complete_of_stopped_bound (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (barrier : Matrix ι ι ℝ) (n : ℕ) (h : History Ω n)
    (hX : ∀ j < n, ∀ q, Loewner (stoppedSum X barrier j q) barrier → ∀ ω, (X j q ω).PosSemidef)
    (hfinal : Loewner (stoppedSum X barrier n h) barrier) : CompleteVisit X barrier n h := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have hprev := loewner_trans (stoppedSum_prev_le X barrier n h
      (fun hq => hX n (Nat.lt_succ_self n) (Fin.init h) hq (h (Fin.last n)))) hfinal
    exact ⟨ih (Fin.init h) (fun j hj => hX j (Nat.lt_succ_of_lt hj)) hprev, hprev⟩

/-- On a complete visit no draw was suppressed, so the actual whole-color
sum equals the stopped sum literally. -/
lemma complete_sum (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (barrier : Matrix ι ι ℝ) (n : ℕ) (h : History Ω n) (hc : CompleteVisit X barrier n h) :
    stoppedSum X barrier n h = partialSum X n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stoppedSum, if_pos hc.2, ih (Fin.init h) hc.1]
    rfl

/-- ONE fixed compensator over the complete palette. No budget is reset at
private/shared boundaries or at a new realized terminal set. -/
theorem stopped_compensator_le
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ) (barrier : Matrix ι ι ℝ)
    (envelope : ℕ → Matrix ι ι ℝ) (n : ℕ)
    (hpos : ∀ j < n, (envelope j).PosSemidef)
    (hmean : ∀ j < n, ∀ h, Loewner (stoppedSum X barrier j h) barrier →
      Loewner (matrixMean (K j h) (X j h)) (envelope j))
    {M : ℝ} (htotal : Loewner (∑ j ∈ Finset.range n, envelope j) (M • 1)) (h : History Ω n) :
    Loewner (compensator K (stoppedIncrement X barrier) n h) (M • 1) := by
  apply loewner_trans (partialSum_le_deterministic _ envelope n ?_ h) htotal
  intro j hj q _
  change Loewner (matrixMean (K j q) (fun ω =>
    if Loewner (stoppedSum X barrier j q) barrier then X j q ω else 0)) (envelope j)
  by_cases hq : Loewner (stoppedSum X barrier j q) barrier
  · simpa only [if_pos hq] using hmean j hj q hq
  · simp only [if_neg hq, matrixMean_const]
    exact (loewner_zero_iff _).mpr (hpos j hj)

/-- A positive-support COMPLETE host visit from the proved whole-PSD M6 tail.
The conditional mean certificate is explicit and belongs to the unconditioned
history kernel. This theorem outputs a history, not a success-conditioned law. -/
theorem exists_complete_visit
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    {b R M tau : ℝ} (hR0 : 0 ≤ R) (n : ℕ)
    (hX : ∀ j < n, ∀ h, Loewner (stoppedSum X (b • 1) j h) (b • 1) → ∀ ω, (X j h ω).PosSemidef)
    (hR : ∀ j < n, ∀ h, Loewner (stoppedSum X (b • 1) j h) (b • 1) →
      ∀ ω, Loewner (X j h ω) (R • 1))
    (hmean : ∀ h, Loewner (compensator K (stoppedIncrement X (b • 1)) n h) (M • 1))
    (htau : 0 < tau) (hsmall : M + tau ≤ b)
    (hbudget : (Fintype.card ι : ℝ) * Psi n R tau < 1) :
    ∃ h : History Ω n, 0 < (StarWindowMatrix.historyLaw K n).weight h ∧
      CompleteVisit X (b • 1) n h ∧ Loewner (partialSum X n h) ((M + tau) • 1) := by
  have hstopR : ∀ j < n, ∀ h ω, Loewner (stoppedIncrement X (b • 1) j h ω) (R • 1) := by
    intro j hj h ω
    unfold stoppedIncrement
    split_ifs with hh
    · exact hR j hj h hh ω
    · exact (loewner_zero_iff _).mpr (Matrix.PosSemidef.one.smul hR0)
  have htail := adapted_whole_psd_upper_tail K (stoppedIncrement X (b • 1)) hR0 n
    (stopped_psd X (b • 1) n hX) hstopR hmean htau
  have htail' : (StarWindowMatrix.historyLaw K n).prob
      (fun h => ¬Loewner (partialSum (stoppedIncrement X (b • 1)) n h) ((M + tau) • 1)) ≤
      (Fintype.card ι : ℝ) * Psi n R tau := by
    convert htail using 1 <;> unfold Psi <;> ring
  obtain ⟨h, hh, hgood⟩ := StarWindowFiniteKernel.exists_positive_outside _ _ (htail'.trans_lt hbudget)
  have hg := Classical.not_not.mp hgood
  rw [stoppedSum_partialSum] at hg
  have hc := complete_of_stopped_bound X (b • 1) n h hX
    (loewner_trans hg (loewner_smul_mono Matrix.PosSemidef.one hsmall))
  exact ⟨h, hh, hc, (complete_sum X (b • 1) n h hc) ▸ hg⟩

/-- The audited host threshold: the FIRST whole crossing is included; the
fixed compensator plus 1/16 is below 1/8. -/
theorem exists_complete_host
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ) {g M : ℝ} (hg : 0 < g) (n : ℕ)
    (hX : ∀ j < n, ∀ h, Loewner (stoppedSum X ((1 / 8 : ℝ) • 1) j h) ((1 / 8 : ℝ) • 1) →
      ∀ ω, (X j h ω).PosSemidef)
    (hR : ∀ j < n, ∀ h, Loewner (stoppedSum X ((1 / 8 : ℝ) • 1) j h) ((1 / 8 : ℝ) • 1) →
      ∀ ω, Loewner (X j h ω) ((2 / g) • 1))
    (hmean : ∀ h, Loewner (compensator K (stoppedIncrement X ((1 / 8 : ℝ) • 1)) n h) (M • 1))
    (hM : M < (1 / (2 ^ 14) : ℝ))
    (hbudget : (Fintype.card ι : ℝ) * Psi n (2 / g) (1 / 16) < 1 / 16) :
    ∃ h : History Ω n, 0 < (StarWindowMatrix.historyLaw K n).weight h ∧
      CompleteVisit X ((1 / 8 : ℝ) • 1) n h ∧
      Loewner (partialSum X n h) ((M + 1 / 16) • 1) :=
  exists_complete_visit K X (by positivity) n hX hR hmean (by norm_num)
    (by norm_num at hM ⊢; linarith) (by linarith)
end StarWindowSweep
