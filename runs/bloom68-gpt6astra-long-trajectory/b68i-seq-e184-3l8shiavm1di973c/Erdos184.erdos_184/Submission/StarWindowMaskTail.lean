import Submission.StarWindowMatrixTail
import Submission.StarWindowFiniteKernelMatrixBridge

/-!
# M6 with supportwise specified-event bounds

The law and its kernels are NEVER changed. At unreachable pasts only the
specified-event function is replaced by false. Thus the pointwise M6 interface
is usable with conditional bounds valid only on the support of the actual law.
The deterministic variance proxy is `pi * n * R^2`, not a random matrix budget.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
open Matrix FiniteLaw StarWindowMatrix
noncomputable section
namespace StarWindowMask
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

/-- The exact polynomial in the controlling sixth-moment audit. -/
def Psi (A R tau : ℝ) : ℝ := R ^ 6 * (40 * A ^ 3 + 60 * A ^ 2 + 4 * A) / tau ^ 6

lemma Psi_nonneg {A R tau : ℝ} (hA : 0 ≤ A) : 0 ≤ Psi A R tau := by
  unfold Psi
  positivity

lemma Psi_mono_A {A B R tau : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    Psi A R tau ≤ Psi B R tau := by
  unfold Psi
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h2 := pow_le_pow_left₀ hA hAB 2
  have h3 := pow_le_pow_left₀ hA hAB 3
  nlinarith

lemma Psi_mono_R {A R S tau : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hRS : R ≤ S) :
    Psi A R tau ≤ Psi A S tau := by
  unfold Psi
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hRS 6) (by positivity)

lemma loewner_finset_sum {ι : Type*} (s : Finset ι) {A B : ι → Matrix V V ℝ}
    (h : ∀ i ∈ s, Loewner (A i) (B i)) : Loewner (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  simpa only [Loewner, Finset.sum_sub_distrib] using
    (Matrix.posSemidef_sum s h)

lemma loewner_smul_mono {B : Matrix V V ℝ} (hB : B.PosSemidef) {a b : ℝ} (hab : a ≤ b) :
    Loewner (a • B) (b • B) := by
  simpa only [Loewner, sub_smul] using hB.smul (sub_nonneg.mpr hab)

lemma partialSum_le_deterministic
    (X : (n : ℕ) → History Ω n → Ω → Matrix V V ℝ) (B : ℕ → Matrix V V ℝ)
    (n : ℕ) (hX : ∀ j < n, ∀ h x, Loewner (X j h x) (B j)) (h : History Ω n) :
    Loewner (partialSum X n h) (∑ j ∈ Finset.range n, B j) := by
  induction n with
  | zero => simp only [partialSum_zero, Finset.range_zero, Finset.sum_empty]; exact loewner_refl 0
  | succ n ih =>
    rw [partialSum, Finset.sum_range_succ]
    exact loewner_add (ih (fun j hj => hX j (Nat.lt_trans hj (Nat.lt_succ_self n))) (Fin.init h))
      (hX n (Nat.lt_succ_self n) (Fin.init h) (h (Fin.last n)))

lemma matrix_history_pos_init (K : (n : ℕ) → History Ω n → Distribution Ω)
    (n : ℕ) (h : History Ω (n + 1)) (hh : 0 < (historyLaw K (n + 1)).weight h) :
    0 < (historyLaw K n).weight (Fin.init h) ∧
      0 < (K n (Fin.init h)).weight (h (Fin.last n)) := by
  simpa only [StarWindowFiniteKernel.historyLaw_eq_matrix_history] using
    StarWindowFiniteKernel.historyLaw_pos_init K n h
      (by simpa only [StarWindowFiniteKernel.historyLaw_eq_matrix_history] using hh)

/-- Matrix processes that agree at positive histories and outcomes have identical
realized sums on support. This includes zero-probability Bernoulli outcomes. -/
lemma partialSum_congr_support (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X Y : (n : ℕ) → History Ω n → Ω → Matrix V V ℝ) (n : ℕ)
    (hXY : ∀ j < n, ∀ h, 0 < (historyLaw K j).weight h →
      ∀ x, 0 < (K j h).weight x → X j h x = Y j h x)
    (h : History Ω n) (hh : 0 < (historyLaw K n).weight h) :
    partialSum X n h = partialSum Y n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hp, hx⟩ := matrix_history_pos_init K n h hh
    rw [partialSum, partialSum,
      ih (fun j hj => hXY j (Nat.lt_trans hj (Nat.lt_succ_self n))) (Fin.init h) hp,
      hXY n (Nat.lt_succ_self n) (Fin.init h) hp (h (Fin.last n)) hx]

/-- Only null histories are changed; the law itself is untouched. -/
def supportedEvent (K : (n : ℕ) → History Ω n → Distribution Ω)
    (P : (n : ℕ) → History Ω n → Ω → Prop) (n : ℕ) (h : History Ω n) (x : Ω) : Prop :=
  0 < (historyLaw K n).weight h ∧ P n h x

lemma supportedEvent_prob_le (K : (n : ℕ) → History Ω n → Distribution Ω)
    (P : (n : ℕ) → History Ω n → Ω → Prop) {pi : ℝ} (hpi : 0 ≤ pi) (n : ℕ)
    (hp : ∀ h, 0 < (historyLaw K n).weight h → (K n h).prob (P n h) ≤ pi)
    (h : History Ω n) : (K n h).prob (supportedEvent K P n h) ≤ pi := by
  by_cases hh : 0 < (historyLaw K n).weight h
  · change (K n h).prob (fun x => 0 < (historyLaw K n).weight h ∧ P n h x) ≤ pi
    simp only [hh, true_and]
    exact hp h hh
  · simpa [supportedEvent, hh, Distribution.prob] using hpi

/-- Rare fixed PSD increments with genuinely adapted specified-event indicators.
The complete frozen sum supplies the pathwise compensator on the SAME law.
All probability hypotheses are only on reachable histories. -/
theorem fixed_indicator_upper_tail
    (K : (n : ℕ) → History Ω n → Distribution Ω) (B : ℕ → Matrix V V ℝ)
    (P : (n : ℕ) → History Ω n → Ω → Prop) {R pi M tau : ℝ}
    (hR : 0 ≤ R) (hpi : 0 ≤ pi) (n : ℕ)
    (hB : ∀ j < n, (B j).PosSemidef)
    (hBR : ∀ j < n, Loewner (B j) (R • 1))
    (hp : ∀ j < n, ∀ h, 0 < (historyLaw K j).weight h → (K j h).prob (P j h) ≤ pi)
    (hTotal : Loewner (∑ j ∈ Finset.range n, B j) (M • 1)) (htau : 0 < tau) :
    (historyLaw K n).prob (fun h => ¬ Loewner
      (partialSum (fun j a x => if P j a x then B j else 0) n h) ((pi * M + tau) • 1)) ≤
      (Fintype.card V : ℝ) * Psi (pi * n) R tau := by
  let P' := supportedEvent K P
  have hprob j (hj : j < n) (h : History Ω j) : (K j h).prob (P' j h) ≤ pi :=
    supportedEvent_prob_le K P hpi j (hp j hj) h
  have hmean (h : History Ω n) : Loewner
      (compensator K (fun j a x => if P' j a x then B j else 0) n h) ((pi * M) • 1) := by
    have hl : Loewner
        (compensator K (fun j a x => if P' j a x then B j else 0) n h)
        (∑ j ∈ Finset.range n, pi • B j) := by
      apply partialSum_le_deterministic
      intro j hj a x
      rw [matrixMean_indicator]
      exact loewner_smul_mono (hB j hj) (hprob j hj a)
    rw [← Finset.smul_sum] at hl
    exact loewner_trans hl (by simpa only [smul_smul] using loewner_smul hTotal hpi)
  have htail := adapted_indicator_psd_upper_tail K (fun j _ => B j) P' hR (fun _ => pi) n
    (fun j hj _ => hB j hj) (fun j hj _ => hBR j hj) (fun _ _ => hpi) hprob hmean htau
  have hs (h : History Ω n) (hh : 0 < (historyLaw K n).weight h) :
      partialSum (fun j a x => if P j a x then B j else 0) n h =
        partialSum (fun j a x => if P' j a x then B j else 0) n h := by
    apply partialSum_congr_support K _ _ n _ h hh
    intro j hj a ha x _
    simp only [P', supportedEvent, ha, true_and]
  calc
    _ ≤ (historyLaw K n).prob (fun h => ¬ Loewner
        (partialSum (fun j a x => if P' j a x then B j else 0) n h) ((pi * M + tau) • 1)) := by
      apply StarWindowFiniteKernel.prob_mono_support
      intro h hh hb
      simpa only [← hs h hh] using hb
    _ ≤ _ := by
      convert htail using 1
      simp only [varianceSum_const, Psi]
      ring

end StarWindowMask
