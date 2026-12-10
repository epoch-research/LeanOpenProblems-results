import Submission.StarWindowScalar

/-!
# Adapted nonnegative bounded increments on actual finite histories

The conditional means are computed from the next-draw kernel. Their sum may
be random and is bounded only pathwise, on terminal positive support. The
compensated exponential is proved by induction through the finite tower.
Bounds are required only at reachable pasts and supported next draws.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowScalar
open FiniteLaw StarWindowFiniteKernel
variable {Ω : Type*} [Fintype Ω]

/-- Sum of actual increments, retaining all preceding choices in each argument. -/
def partialSum (X : (n : ℕ) → History Ω n → Ω → ℝ) : (n : ℕ) → History Ω n → ℝ
  | 0, _ => 0
  | n + 1, h => partialSum X n (Fin.init h) + X n (Fin.init h) (h (Fin.last n))

@[simp] lemma partialSum_zero (X : (n : ℕ) → History Ω n → Ω → ℝ) (h : History Ω 0) :
    partialSum X 0 h = 0 := rfl

@[simp] lemma partialSum_snoc (X : (n : ℕ) → History Ω n → Ω → ℝ)
    (n : ℕ) (h : History Ω n) (x : Ω) :
    partialSum X (n + 1) (Fin.snoc h x) = partialSum X n h + X n h x := by
  simp only [partialSum, Fin.init_snoc, Fin.snoc_last]

/-- The sum of computed predictable means, not an input compensator field. -/
def predictableSum (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → ℝ) : (n : ℕ) → History Ω n → ℝ :=
  partialSum (fun n h _ => (K n h).expectation (X n h))

@[simp] lemma predictableSum_zero (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → ℝ) (h : History Ω 0) : predictableSum K X 0 h = 0 := rfl

@[simp] lemma predictableSum_snoc (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → ℝ) (n : ℕ) (h : History Ω n) (x : Ω) :
    predictableSum K X (n + 1) (Fin.snoc h x) =
      predictableSum K X n h + (K n h).expectation (X n h) :=
  partialSum_snoc _ n h x

lemma partialSum_nonneg (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → ℝ) (n : ℕ)
    (hX : ∀ t < n, ∀ h, 0 < (historyLaw K t).weight h →
      ∀ x, 0 < (K t h).weight x → 0 ≤ X t h x)
    (h : History Ω n) (hh : 0 < (historyLaw K n).weight h) : 0 ≤ partialSum X n h := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨hp, hx⟩ := historyLaw_pos_init K n h hh
    exact add_nonneg (ih (fun t ht => hX t (Nat.lt_trans ht (Nat.lt_succ_self n))) _ hp)
      (hX n (Nat.lt_succ_self n) _ hp _ hx)

lemma partialSum_eq_zero (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → ℝ) (n : ℕ)
    (hX : ∀ t < n, ∀ h, 0 < (historyLaw K t).weight h →
      ∀ x, 0 < (K t h).weight x → X t h x = 0)
    (h : History Ω n) (hh : 0 < (historyLaw K n).weight h) : partialSum X n h = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hp, hx⟩ := historyLaw_pos_init K n h hh
    rw [partialSum, ih (fun t ht => hX t (Nat.lt_trans ht (Nat.lt_succ_self n))) _ hp,
      hX n (Nat.lt_succ_self n) _ hp _ hx, add_zero]

lemma predictableSum_nonneg (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → ℝ) (n : ℕ)
    (hX : ∀ t < n, ∀ h, 0 < (historyLaw K t).weight h →
      ∀ x, 0 < (K t h).weight x → 0 ≤ X t h x)
    (h : History Ω n) (hh : 0 < (historyLaw K n).weight h) : 0 ≤ predictableSum K X n h := by
  apply partialSum_nonneg K _ n _ h hh
  intro t ht a ha _ _
  exact expect_nonneg_support (K t a) (hX t ht a ha)

/-- Finite supermartingale induction, with no deterministic per-step mean bound. -/
theorem adapted_compensated_mgf (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → ℝ) {b : ℝ} (hb : 0 < b) (n : ℕ)
    (hX : ∀ t < n, ∀ h, 0 < (historyLaw K t).weight h →
      ∀ x, 0 < (K t h).weight x → 0 ≤ X t h x ∧ X t h x ≤ b) :
    (historyLaw K n).expectation (fun h =>
      Real.exp (partialSum X n h / b - 2 * predictableSum K X n h / b)) ≤ 1 := by
  induction n with
  | zero => simp only [partialSum_zero, predictableSum_zero, zero_div, mul_zero,
      sub_self, Real.exp_zero, expect_const, le_refl]
  | succ n ih =>
    rw [historyLaw_expectation_succ]
    simp only [partialSum_snoc, predictableSum_snoc]
    exact (expect_mono_support (historyLaw K n) (fun h hh =>
      conditional_exp_step (K n h) (X n h) hb (hX n (Nat.lt_succ_self n) h hh)
        (partialSum X n h) (predictableSum K X n h))).trans
      (ih (fun t ht => hX t (Nat.lt_trans ht (Nat.lt_succ_self n))))

/-- Pathwise predictable-mean budget implies an unconditional MGF bound. -/
theorem adapted_mgf (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → ℝ) {b m : ℝ} (hb : 0 < b) (n : ℕ)
    (hX : ∀ t < n, ∀ h, 0 < (historyLaw K t).weight h →
      ∀ x, 0 < (K t h).weight x → 0 ≤ X t h x ∧ X t h x ≤ b)
    (hm : ∀ h, 0 < (historyLaw K n).weight h → predictableSum K X n h ≤ m) :
    (historyLaw K n).expectation (fun h => Real.exp (partialSum X n h / b)) ≤
      Real.exp (2 * m / b) := by
  calc
    _ ≤ (historyLaw K n).expectation (fun h => Real.exp (2 * m / b) *
        Real.exp (partialSum X n h / b - 2 * predictableSum K X n h / b)) := by
      apply expect_mono_support
      intro h hh
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hc := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hm h hh) (by norm_num : (0 : ℝ) ≤ 2)) hb.le
      linarith
    _ = Real.exp (2 * m / b) * (historyLaw K n).expectation (fun h =>
        Real.exp (partialSum X n h / b - 2 * predictableSum K X n h / b)) := expect_mul _ _ _
    _ ≤ Real.exp (2 * m / b) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (adapted_compensated_mgf K X hb n hX) (Real.exp_pos (2 * m / b)).le

/-- The requested scalar adapted tail. The mean budget is pathwise and may
come from arbitrarily correlated return requests or adaptive color choices. -/
theorem adapted_tail (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → ℝ) {b m : ℝ} (hb : 0 < b) (n : ℕ)
    (hX : ∀ t < n, ∀ h, 0 < (historyLaw K t).weight h →
      ∀ x, 0 < (K t h).weight x → 0 ≤ X t h x ∧ X t h x ≤ b)
    (hm : ∀ h, 0 < (historyLaw K n).weight h → predictableSum K X n h ≤ m) (s : ℝ) :
    (historyLaw K n).prob (fun h => 2 * m + b * s < partialSum X n h) ≤ Real.exp (-s) :=
  tail_of_normalized_mgf _ _ hb (adapted_mgf K X hb n hX hm) s

/-- The same theorem includes the degenerate bound `b = 0`. -/
theorem adapted_tail_nonneg (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X : (n : ℕ) → History Ω n → Ω → ℝ) {b m : ℝ} (hb : 0 ≤ b) (n : ℕ)
    (hX : ∀ t < n, ∀ h, 0 < (historyLaw K t).weight h →
      ∀ x, 0 < (K t h).weight x → 0 ≤ X t h x ∧ X t h x ≤ b)
    (hm : ∀ h, 0 < (historyLaw K n).weight h → predictableSum K X n h ≤ m) (s : ℝ) :
    (historyLaw K n).prob (fun h => 2 * m + b * s < partialSum X n h) ≤ Real.exp (-s) := by
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · subst b
    have h0 : ∀ h, 0 < (historyLaw K n).weight h → partialSum X n h = 0 :=
      partialSum_eq_zero K X n (fun t ht h hh x hx =>
        le_antisymm (hX t ht h hh x hx).2 (hX t ht h hh x hx).1)
    obtain ⟨h, hh⟩ := (historyLaw K n).exists_pos
    have hm0 : 0 ≤ m := (predictableSum_nonneg K X n
      (fun t ht h hh x hx => (hX t ht h hh x hx).1) h hh).trans (hm h hh)
    rw [Distribution.prob_eq_zero_of_support _ _ (fun h hh => by rw [h0 h hh]; nlinarith)]
    exact (Real.exp_pos _).le
  · exact adapted_tail K X hbpos n hX hm s

/-- Averaging conditional return/color estimates over an original finite
preprocessing law. This does not condition on the final candidate's success. -/
theorem two_stage_adapted_tail {A : Type*} [Fintype A] (ν : Distribution A)
    (K : A → (n : ℕ) → History Ω n → Distribution Ω)
    (X : A → (n : ℕ) → History Ω n → Ω → ℝ) {b : ℝ} (hb : 0 < b) (m : A → ℝ) (n : ℕ)
    (hX : ∀ a, 0 < ν.weight a → ∀ t < n, ∀ h, 0 < (historyLaw (K a) t).weight h →
      ∀ x, 0 < (K a t h).weight x → 0 ≤ X a t h x ∧ X a t h x ≤ b)
    (hm : ∀ a, 0 < ν.weight a → ∀ h, 0 < (historyLaw (K a) n).weight h →
      predictableSum (K a) (X a) n h ≤ m a) (s : ℝ) :
    (joint ν (fun a => historyLaw (K a) n)).prob
      (fun p => 2 * m p.1 + b * s < partialSum (X p.1) n p.2) ≤ Real.exp (-s) := by
  apply prob_joint_le
  intro a ha
  exact adapted_tail (K a) (X a) hb n (hX a ha) (hm a ha) s

end StarWindowScalar
