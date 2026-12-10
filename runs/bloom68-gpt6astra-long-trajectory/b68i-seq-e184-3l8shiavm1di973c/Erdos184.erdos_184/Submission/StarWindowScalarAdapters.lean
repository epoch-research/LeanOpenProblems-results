import Submission.StarWindowBernoulli
import Submission.StarWindowFiniteKernelUniform

/-!
# Return and color adapters for actual finite kernels

These results consume actual candidate sets, actual history-dependent kernels,
and computed probability/occurrence budgets. They supply the scalar plumbing
for returns and four-label color masks without inventing graph data. In the
two-stage result, independent SOURCES are sampled first; the later requests
are arbitrarily adapted and need not be independent of one another.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowScalar
open FiniteLaw StarWindowFiniteKernel StarWindowBernoulli
variable {Ω : Type*} [Fintype Ω]

lemma partialSum_mono_support (K : (n : ℕ) → History Ω n → Distribution Ω)
    (X Y : (n : ℕ) → History Ω n → Ω → ℝ) (n : ℕ)
    (hXY : ∀ t < n, ∀ h, 0 < (historyLaw K t).weight h →
      ∀ x, 0 < (K t h).weight x → X t h x ≤ Y t h x)
    (h : History Ω n) (hh : 0 < (historyLaw K n).weight h) :
    partialSum X n h ≤ partialSum Y n h := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨hp, hx⟩ := historyLaw_pos_init K n h hh
    exact add_le_add (ih (fun t ht => hXY t (Nat.lt_trans ht (Nat.lt_succ_self n))) _ hp)
      (hXY n (Nat.lt_succ_self n) _ hp _ hx)

lemma partialSum_deterministic (a : ℕ → ℝ) (n : ℕ) (h : History Ω n) :
    partialSum (fun t _ _ => a t) n h = ∑ t ∈ Finset.range n, a t := by
  induction n with
  | zero => simp
  | succ n ih => rw [partialSum, ih, Finset.sum_range_succ]

lemma expectation_indicator_mul (μ : Distribution Ω) (P : Ω → Prop) (w : ℝ) :
    μ.expectation (fun x => w * if P x then 1 else 0) = w * μ.prob P := by
  rw [expect_mul, Distribution.prob_eq_expectation]

/-- Conditional event increments, with realized predictable envelope budgets. -/
theorem adapted_weighted_indicator_tail
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (P : (n : ℕ) → History Ω n → Ω → Prop)
    (w q : (n : ℕ) → History Ω n → ℝ) {b m : ℝ} (hb : 0 < b) (n : ℕ)
    (hw : ∀ t < n, ∀ h, 0 < (historyLaw K t).weight h → 0 ≤ w t h ∧ w t h ≤ b)
    (hq : ∀ t < n, ∀ h, 0 < (historyLaw K t).weight h → (K t h).prob (P t h) ≤ q t h)
    (hm : ∀ h, 0 < (historyLaw K n).weight h →
      partialSum (fun t a _ => w t a * q t a) n h ≤ m) (s : ℝ) :
    (historyLaw K n).prob (fun h => 2 * m + b * s <
      partialSum (fun t a x => w t a * if P t a x then 1 else 0) n h) ≤ Real.exp (-s) := by
  apply adapted_tail K _ hb n
  · intro t ht h hh x _
    split_ifs
    · simpa only [mul_one] using hw t ht h hh
    · simp only [mul_zero]
      exact ⟨le_rfl, hb.le⟩
  · intro h hh
    apply (partialSum_mono_support K _ (fun t a _ => w t a * q t a) n _ h hh).trans (hm h hh)
    intro t ht a ha _ _
    change (K t a).expectation (fun x => w t a * if P t a x then 1 else 0) ≤ _
    rw [expectation_indicator_mul]
    exact mul_le_mul_of_nonneg_left (hq t ht a ha) (hw t ht a ha).1

/-- Unit increments for adapted target counts. -/
theorem adapted_indicator_tail (K : (n : ℕ) → History Ω n → Distribution Ω)
    (P : (n : ℕ) → History Ω n → Ω → Prop) (q : (n : ℕ) → History Ω n → ℝ)
    {m : ℝ} (n : ℕ)
    (hq : ∀ t < n, ∀ h, 0 < (historyLaw K t).weight h → (K t h).prob (P t h) ≤ q t h)
    (hm : ∀ h, 0 < (historyLaw K n).weight h → partialSum (fun t a _ => q t a) n h ≤ m)
    (s : ℝ) :
    (historyLaw K n).prob (fun h => 2 * m + s <
      partialSum (fun t a x => if P t a x then 1 else 0) n h) ≤ Real.exp (-s) := by
  simpa only [one_mul] using adapted_weighted_indicator_tail K P (fun _ _ => 1) q
    (b := 1) (m := m) (by norm_num) n (fun _ _ _ _ => by norm_num) hq
    (by simpa only [one_mul] using hm) s

/-- The four-label color-mask scalar bound. Weights are frozen before coloring;
the choice of color may depend on the entire preceding coloring history. -/
theorem four_label_color_tail (K : (n : ℕ) → History Ω n → Distribution Ω)
    (P : (n : ℕ) → History Ω n → Ω → Prop) (w : ℕ → ℝ) {π W : ℝ} (hπ : 0 ≤ π) (n : ℕ)
    (hw : ∀ t < n, 0 ≤ w t ∧ w t ≤ 4)
    (hπP : ∀ t < n, ∀ h, 0 < (historyLaw K t).weight h → (K t h).prob (P t h) ≤ π)
    (hW : (∑ t ∈ Finset.range n, w t) ≤ W) (s : ℝ) :
    (historyLaw K n).prob (fun h => 2 * (π * W) + 4 * s <
      partialSum (fun t a x => w t * if P t a x then 1 else 0) n h) ≤ Real.exp (-s) := by
  apply adapted_weighted_indicator_tail K P (fun t _ => w t) (fun _ _ => π)
    (by norm_num) n (fun t ht _ _ => hw t ht) hπP _ s
  intro h _
  rw [partialSum_deterministic, ← Finset.sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hW hπ

/-- Actual uniform available-row kernels, with explicit off-support fallback. -/
theorem uniform_target_tail
    (A : (n : ℕ) → History Ω n → Finset Ω) (fallback target : Ω)
    (a : (n : ℕ) → History Ω n → ℝ) {m : ℝ} (n : ℕ)
    (ha : ∀ t < n, ∀ h,
      0 < (historyLaw (fun t h => uniformOr (A t h) fallback) t).weight h →
        0 < a t h ∧ a t h ≤ (A t h).card)
    (hm : ∀ h, 0 < (historyLaw (fun t h => uniformOr (A t h) fallback) n).weight h →
      partialSum (fun t h _ => 1 / a t h) n h ≤ m) (s : ℝ) :
    (historyLaw (fun t h => uniformOr (A t h) fallback) n).prob (fun h => 2 * m + s <
      partialSum (fun _ _ x => if x = target then 1 else 0) n h) ≤ Real.exp (-s) := by
  apply adapted_indicator_tail _ (fun _ _ x => x = target) (fun t h => 1 / a t h) n _ hm s
  intro t ht h hh
  rw [prob_singleton]
  exact uniformOr_weight_le (A t h) fallback (ha t ht h hh).1 (ha t ht h hh).2 target

/-- Original independent source law followed by an arbitrary adapted return
kernel. This is the two scalar stages of the audited receiver-load argument.
For normal returns take `c=4, b=t/32, m=p*t`; the threshold becomes
`16*p*t + (t/4)*s + s`, with total failure probability at most `2*exp(-s)`. -/
theorem source_then_adapted_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (a : ι → ℝ)
    {b m c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ b)
    (hmean : (∑ i, a i * q i) ≤ m)
    (K : (ι → Bool) → (n : ℕ) → History Ω n → Distribution Ω)
    (Y : (ι → Bool) → (n : ℕ) → History Ω n → Ω → ℝ) (n : ℕ)
    (hY : ∀ x, 0 < (sample q hq0 hq1).weight x → ∀ t < n, ∀ h,
      0 < (historyLaw (K x) t).weight h → ∀ z, 0 < (K x t h).weight z →
        0 ≤ Y x t h z ∧ Y x t h z ≤ 1)
    (hbudget : ∀ x, 0 < (sample q hq0 hq1).weight x → ∀ h,
      0 < (historyLaw (K x) n).weight h → predictableSum (K x) (Y x) n h ≤ c * weighted a x)
    (s : ℝ) :
    (joint (sample q hq0 hq1) (fun x => historyLaw (K x) n)).prob
      (fun p => 4 * c * m + (2 * c * b + 1) * s < partialSum (Y p.1) n p.2) ≤
        2 * Real.exp (-s) := by
  let μ := joint (sample q hq0 hq1) (fun x => historyLaw (K x) n)
  have hsource := weighted_source_tail q hq0 hq1 a hb ha hmean s
  have hreturn := two_stage_adapted_tail (sample q hq0 hq1) K Y
    (b := 1) (by norm_num) (fun x => c * weighted a x) n hY hbudget s
  simp only [one_mul] at hreturn
  calc
    _ ≤ μ.prob (fun p => (2 * m + b * s < weighted a p.1) ∨
        (2 * (c * weighted a p.1) + s < partialSum (Y p.1) n p.2)) := by
      apply prob_mono
      intro p hp
      by_cases hx : 2 * m + b * s < weighted a p.1
      · exact Or.inl hx
      · right
        have hw := mul_le_mul_of_nonneg_left (le_of_not_gt hx) hc
        nlinarith
    _ ≤ μ.prob (fun p => 2 * m + b * s < weighted a p.1) +
        μ.prob (fun p => 2 * (c * weighted a p.1) + s < partialSum (Y p.1) n p.2) :=
      prob_or_le μ _ _
    _ = (sample q hq0 hq1).prob (fun x => 2 * m + b * s < weighted a x) +
        μ.prob (fun p => 2 * (c * weighted a p.1) + s < partialSum (Y p.1) n p.2) := by
      congr 1
      exact prob_joint_fst_event (sample q hq0 hq1) (fun x => historyLaw (K x) n)
        (fun x => 2 * m + b * s < weighted a x)
    _ ≤ Real.exp (-s) + Real.exp (-s) := add_le_add hsource hreturn
    _ = _ := by ring

end StarWindowScalar
