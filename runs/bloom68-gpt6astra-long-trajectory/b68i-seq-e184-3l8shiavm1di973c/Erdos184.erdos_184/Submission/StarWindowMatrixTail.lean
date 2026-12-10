import Submission.StarWindowMatrixAdapted

/-!
# Polynomial Euclidean matrix upper tails for finite adapted sums

A failed scalar-identity Loewner upper bound forces a large sixth trace
moment by real symmetric diagonalization. Finite weighted Markov then gives
the polynomial tail. The PSD corollaries center actual increments and use
actual pathwise conditional-mean compensators.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0

open scoped BigOperators Classical
open Matrix FiniteLaw
noncomputable section
namespace StarWindowMatrix

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- Finite weighted Markov in event form. -/
lemma finite_markov (μ : Distribution Ω) (P : Ω → Prop) (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) (hP : ∀ ω, P ω → t ≤ f ω) :
    μ.prob P ≤ μ.expectation f / t := by
  apply (le_div_iff₀ ht).mpr
  rw [Distribution.prob, Distribution.expectation, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hp : P ω
  · simpa only [if_pos hp] using mul_le_mul_of_nonneg_left (hP ω hp) (μ.nonneg ω)
  · simp only [if_neg hp, zero_mul]
    exact mul_nonneg (μ.nonneg ω) (hf ω)

lemma prob_mono (μ : Distribution Ω) {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) :
    μ.prob P ≤ μ.prob Q := by
  apply Finset.sum_le_sum
  intro ω _
  by_cases hp : P ω
  · simp only [if_pos hp, if_pos (h ω hp), le_refl]
  · simp only [if_neg hp]
    split_ifs <;> first | exact μ.nonneg ω | exact le_rfl

/-- The polynomial spectral test, including empty matrix dimension. -/
lemma sixth_le_trace_of_not_loewner {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    {τ : ℝ} (hτ : 0 ≤ τ) (hbad : ¬ Loewner S (τ • 1)) : τ ^ 6 ≤ (S ^ 6).trace := by
  rw [loewner_scalar_iff_eigenvalues hS τ] at hbad
  push Not at hbad
  obtain ⟨i, hi⟩ := hbad
  rw [trace_pow_eq_sum hS]
  calc
    τ ^ 6 ≤ hS.eigenvalues i ^ 6 := pow_le_pow_left₀ hτ hi.le 6
    _ ≤ ∑ j, hS.eigenvalues j ^ 6 :=
      Finset.single_le_sum (f := fun j => hS.eigenvalues j ^ 6)
        (fun j _ => by positivity) (Finset.mem_univ i)

/-- Arbitrary finite symmetric-matrix law: the actual sixth trace moment controls the upper tail. -/
theorem sixth_trace_markov (μ : Distribution Ω) (S : Ω → Matrix ι ι ℝ)
    (hS : ∀ ω, (S ω).IsHermitian) {τ : ℝ} (hτ : 0 < τ) :
    μ.prob (fun ω => ¬ Loewner (S ω) (τ • 1)) ≤
      μ.expectation (fun ω => (S ω ^ 6).trace) / τ ^ 6 := by
  apply finite_markov μ _ _ (fun ω => trace_even_nonneg (hS ω) 3) (pow_pos hτ 6)
  exact fun ω hbad => sixth_le_trace_of_not_loewner (hS ω) hτ.le hbad

/-- Complete finite adapted centered upper-tail theorem. -/
theorem adapted_upper_tail
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (Y : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (R : ℝ) (v : ℕ → ℝ) (n : ℕ) (hv : ∀ j < n, 0 ≤ v j)
    (hStep : ∀ j < n, ∀ h, IncrementControl (K j h) (Y j h) R (v j))
    {τ : ℝ} (hτ : 0 < τ) :
    (historyLaw K n).prob (fun h => ¬ Loewner (partialSum Y n h) (τ • 1)) ≤
      (Fintype.card ι : ℝ) * (40 * varianceSum v n ^ 3 +
        60 * R ^ 2 * varianceSum v n ^ 2 + 4 * R ^ 4 * varianceSum v n) / τ ^ 6 := by
  apply (sixth_trace_markov (historyLaw K n) (partialSum Y n)
    (fun h => partialSum_hermitian Y n (fun j hj h ω => (hStep j hj h).hermitian ω) h) hτ).trans
  exact div_le_div_of_nonneg_right (adapted_sixth_moment K Y R v n hv hStep) (by positivity)

/-- Increments centered under their actual history-dependent next-outcome law. -/
def centeredIncrements
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (n : ℕ) (h : History Ω n) : Ω → Matrix ι ι ℝ := centered (K n h) (X n h)

/-- The actual predictable finite conditional-mean sum, evaluated pathwise. -/
def compensator
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (n : ℕ) (h : History Ω n) : Matrix ι ι ℝ :=
  partialSum (fun j q _ => matrixMean (K j q) (X j q)) n h

lemma partialSum_centered
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (n : ℕ) (h : History Ω n) :
    partialSum (centeredIncrements K X) n h = partialSum X n h - compensator K X n h := by
  induction n with
  | zero => simp only [partialSum_zero, compensator, sub_self]
  | succ n ih =>
    simp only [partialSum, compensator, centeredIncrements, centered]
    rw [ih]
    unfold compensator
    abel

/-- Deterministic mean compensation: a failed uncentered upper bound forces a centered failure. -/
lemma not_loewner_of_compensated {X Y A : Matrix ι ι ℝ} {M τ : ℝ}
    (heq : Y = X - A) (hA : Loewner A (M • 1))
    (hbad : ¬ Loewner X ((M + τ) • 1)) : ¬ Loewner Y (τ • 1) := by
  intro hY
  have h := loewner_add hY hA
  rw [heq, sub_add_cancel, ← add_smul, add_comm τ M] at h
  exact hbad h

/-- Compensated upper tail under legitimate local martingale inputs.
The mean bound is on the actual pathwise sum, not on its unconditional expectation. -/
theorem adapted_compensated_upper_tail
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (R : ℝ) (v : ℕ → ℝ) (n : ℕ) (hv : ∀ j < n, 0 ≤ v j)
    (hStep : ∀ j < n, ∀ h, IncrementControl (K j h) (centered (K j h) (X j h)) R (v j))
    {M τ : ℝ} (hM : ∀ h, Loewner (compensator K X n h) (M • 1)) (hτ : 0 < τ) :
    (historyLaw K n).prob (fun h => ¬ Loewner (partialSum X n h) ((M + τ) • 1)) ≤
      (Fintype.card ι : ℝ) * (40 * varianceSum v n ^ 3 +
        60 * R ^ 2 * varianceSum v n ^ 2 + 4 * R ^ 4 * varianceSum v n) / τ ^ 6 := by
  apply (prob_mono (historyLaw K n) (fun h hbad =>
    not_loewner_of_compensated (partialSum_centered K X n h) (hM h) hbad)).trans
  exact adapted_upper_tail K (centeredIncrements K X) R v n hv hStep hτ

/-- PSD-increment upper tail from explicit uncentered second-moment bounds. -/
theorem adapted_psd_upper_tail
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    (R : ℝ) (v : ℕ → ℝ) (n : ℕ) (hv : ∀ j < n, 0 ≤ v j)
    (hX : ∀ j < n, ∀ h ω, (X j h ω).PosSemidef)
    (hR : ∀ j < n, ∀ h ω, Loewner (X j h ω) (R • 1))
    (hV : ∀ j < n, ∀ h, Loewner (matrixMean (K j h) (fun ω => X j h ω ^ 2)) (v j • 1))
    {M τ : ℝ} (hM : ∀ h, Loewner (compensator K X n h) (M • 1)) (hτ : 0 < τ) :
    (historyLaw K n).prob (fun h => ¬ Loewner (partialSum X n h) ((M + τ) • 1)) ≤
      (Fintype.card ι : ℝ) * (40 * varianceSum v n ^ 3 +
        60 * R ^ 2 * varianceSum v n ^ 2 + 4 * R ^ 4 * varianceSum v n) / τ ^ 6 := by
  exact adapted_compensated_upper_tail K X R v n hv
    (fun j hj h => psd_centered_control (K j h) (hX j hj h) (hR j hj h) (hV j hj h)) hM hτ

lemma varianceSum_const (c : ℝ) (n : ℕ) : varianceSum (fun _ => c) n = (n : ℝ) * c := by
  simp [varianceSum]

/-- Whole PSD increments: `V = n R²`, with no matrix variance assumption left to discharge. -/
theorem adapted_whole_psd_upper_tail
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → Matrix ι ι ℝ)
    {R : ℝ} (hR0 : 0 ≤ R) (n : ℕ)
    (hX : ∀ j < n, ∀ h ω, (X j h ω).PosSemidef)
    (hR : ∀ j < n, ∀ h ω, Loewner (X j h ω) (R • 1))
    {M τ : ℝ} (hM : ∀ h, Loewner (compensator K X n h) (M • 1)) (hτ : 0 < τ) :
    (historyLaw K n).prob (fun h => ¬ Loewner (partialSum X n h) ((M + τ) • 1)) ≤
      (Fintype.card ι : ℝ) * (40 * ((n : ℝ) * R ^ 2) ^ 3 +
        60 * R ^ 2 * ((n : ℝ) * R ^ 2) ^ 2 + 4 * R ^ 4 * ((n : ℝ) * R ^ 2)) / τ ^ 6 := by
  simpa only [varianceSum_const] using
    adapted_compensated_upper_tail K X R (fun _ => R ^ 2) n (fun _ _ => sq_nonneg R)
      (fun j hj h => whole_psd_control (K j h) hR0 (hX j hj h) (hR j hj h)) hM hτ

/-- Rare specified-event PSD increments: the proxy is `v_j = pi_j R²`.
Both the event and the fixed conditional matrix may depend on the entire past. -/
theorem adapted_indicator_psd_upper_tail
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (B : (n : ℕ) → History Ω n → Matrix ι ι ℝ)
    (P : (n : ℕ) → History Ω n → Ω → Prop)
    {R : ℝ} (hR0 : 0 ≤ R) (pi : ℕ → ℝ) (n : ℕ)
    (hB : ∀ j < n, ∀ h, (B j h).PosSemidef)
    (hBR : ∀ j < n, ∀ h, Loewner (B j h) (R • 1))
    (hpi : ∀ j < n, 0 ≤ pi j)
    (hp : ∀ j < n, ∀ h, (K j h).prob (P j h) ≤ pi j)
    {M τ : ℝ}
    (hM : ∀ h, Loewner (compensator K (fun j q ω => if P j q ω then B j q else 0) n h) (M • 1))
    (hτ : 0 < τ) :
    (historyLaw K n).prob (fun h => ¬ Loewner
      (partialSum (fun j q ω => if P j q ω then B j q else 0) n h) ((M + τ) • 1)) ≤
      (Fintype.card ι : ℝ) * (40 * varianceSum (fun j => pi j * R ^ 2) n ^ 3 +
        60 * R ^ 2 * varianceSum (fun j => pi j * R ^ 2) n ^ 2 +
        4 * R ^ 4 * varianceSum (fun j => pi j * R ^ 2) n) / τ ^ 6 := by
  exact adapted_compensated_upper_tail K (fun j q ω => if P j q ω then B j q else 0)
    R (fun j => pi j * R ^ 2) n (fun j hj => mul_nonneg (hpi j hj) (sq_nonneg R))
    (fun j hj h => indicator_psd_control (K j h) (P j h) (hB j hj h) hR0 (hBR j hj h) (hp j hj h))
    hM hτ

end StarWindowMatrix
