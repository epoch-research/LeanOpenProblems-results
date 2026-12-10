import Submission.StarWindowHalfLaw

/-!
# First failure in a finite, unconditioned experiment

Only supported passing prefixes need a one-step estimate. The underlying
kernels are NEVER normalized on success; failed prefixes remain in the law.
The generic statement below is subsequently instantiated with the proved
physical puncture theorem, not exported as an assumed reservoir oracle.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReservoir
open FiniteLaw StarWindowFiniteKernel StarWindowHalf
variable {Ω : Type*} [Fintype Ω]

/-- All stage tests have passed along the actual prefix. -/
def Passed (test : (n : ℕ) → History Ω n → Ω → Prop) :
    (n : ℕ) → History Ω n → Prop
  | 0, _ => True
  | n + 1, h => Passed test n (Fin.init h) ∧ test n (Fin.init h) (h (Fin.last n))

@[simp] lemma passed_snoc (test : (n : ℕ) → History Ω n → Ω → Prop)
    (n : ℕ) (h : History Ω n) (x : Ω) :
    Passed test (n + 1) (Fin.snoc h x) ↔ Passed test n h ∧ test n h x := by
  simp [Passed]

/-- Union bound for the FIRST failed stage, under the original finite law.
Conditional assumptions are needed only at supported prefixes that passed. -/
theorem first_failure_le (K : (n : ℕ) → History Ω n → Distribution Ω)
    (test : (n : ℕ) → History Ω n → Ω → Prop) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ)
    (hstep : ∀ n < k, ∀ h, 0 < (historyLaw K n).weight h → Passed test n h →
      (K n h).prob (fun x => ¬test n h x) ≤ ε) :
    (historyLaw K k).prob (fun h => ¬Passed test k h) ≤ (k : ℝ) * ε := by
  induction k with
  | zero => simp [historyLaw, Passed, Distribution.prob_pointMass]
  | succ k ih =>
    have hold := ih (fun n hn => hstep n (Nat.lt_trans hn (Nat.lt_succ_self k)))
    calc
      _ = (joint (historyLaw K k) (K k)).prob
          (fun p => ¬Passed test k p.1 ∨ ¬test k p.1 p.2) := by
        rw [historyLaw, prob_map]
        congr 1
        funext p
        simp only [passed_snoc, not_and_or]
      _ ≤ (historyLaw K k).prob (fun h => ¬Passed test k h) + ε :=
        two_stage_failure_le _ _ (Passed test k) (fun p => ¬test k p.1 p.2) hε
          (hstep k (Nat.lt_succ_self k))
      _ ≤ (k : ℝ) * ε + ε := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * ε := by push_cast; ring

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma passed_invariant (good : ℕ → (V → Bool) → Prop) (hinit : good 0 full)
    (n : ℕ) (h : History (V → Bool) n)
    (hp : Passed (fun j a x => good (j + 1) (thin (run j a) x)) n h) :
    good n (run n h) := by
  cases n with
  | zero => exact hinit
  | succ n => exact hp.2

/-- A useful state-level corollary, still proved by the first failure of the
UNCONDITIONED sequence of independent original-label punctures. -/
theorem stages_failure_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (good : ℕ → (V → Bool) → Prop) (hinit : good 0 full)
    {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ)
    (hstep : ∀ n < k, ∀ x, good n x →
      (coin V q hq0 hq1).prob (fun y => ¬good (n + 1) (thin x y)) ≤ ε) :
    (stages q hq0 hq1 k).prob (fun x => ¬good k x) ≤ (k : ℝ) * ε := by
  rw [← history_map_run, prob_map]
  apply (prob_mono _ (fun h hb hp => hb (passed_invariant good hinit k h hp))).trans
  apply first_failure_le _ _ hε
  intro n hn h _ hp
  exact hstep n hn (run n h) (passed_invariant good hinit n h hp)

end StarWindowReservoir
