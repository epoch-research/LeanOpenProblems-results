import Submission.StarWindowFiniteKernel
import Mathlib.Algebra.BigOperators.Field

/-!
# Finite event inequalities and genuine conditioning

Conditioning is only defined when the event has positive probability. In
particular, an unreachable history is never assigned a fictitious normalized
conditional law. The kernel is proved to be the conditional next-draw law at
every positive history, rather than being postulated to have this meaning.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowFiniteKernel
open FiniteLaw

variable {Ω H : Type*} [Fintype Ω] [Fintype H]

lemma expect_ite_const (μ : Distribution Ω) (P : Prop) [Decidable P] (f g : Ω → ℝ) :
    μ.expectation (fun x => if P then f x else g x) =
      if P then μ.expectation f else μ.expectation g := by
  by_cases h : P <;> simp [h]

lemma prob_singleton (μ : Distribution Ω) (x : Ω) : μ.prob (fun y => y = x) = μ.weight x := by
  simp [Distribution.prob]

lemma prob_mono_support (μ : Distribution Ω) {P Q : Ω → Prop}
    (h : ∀ x, 0 < μ.weight x → P x → Q x) : μ.prob P ≤ μ.prob Q := by
  rw [Distribution.prob_eq_expectation, Distribution.prob_eq_expectation]
  apply expect_mono_support
  intro x hx
  by_cases hp : P x
  · simp [hp, h x hx hp]
  · simp only [if_neg hp]
    split_ifs <;> norm_num

lemma prob_mono (μ : Distribution Ω) {P Q : Ω → Prop} (h : ∀ x, P x → Q x) :
    μ.prob P ≤ μ.prob Q := prob_mono_support μ fun x _ => h x

lemma prob_compl (μ : Distribution Ω) (P : Ω → Prop) :
    μ.prob (fun x => ¬P x) = 1 - μ.prob P := by
  have h : μ.prob P + μ.prob (fun x => ¬P x) = 1 := by
    rw [Distribution.prob_eq_expectation, Distribution.prob_eq_expectation, ← expect_add]
    convert expect_const μ 1 using 1
    congr 1
    funext x
    split_ifs <;> norm_num
  linarith

/-- Finite union bound; events need not be independent. -/
lemma prob_union_le {ι : Type*} (μ : Distribution Ω) (s : Finset ι) (P : ι → Ω → Prop) :
    μ.prob (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, μ.prob (P i) := by
  simp_rw [Distribution.prob_eq_expectation]
  rw [← expect_sum]
  apply expect_mono
  intro x
  by_cases h : ∃ i ∈ s, P i x
  · obtain ⟨i, hi, hp⟩ := h
    rw [if_pos (show ∃ j ∈ s, P j x from ⟨i, hi, hp⟩)]
    calc
      (1 : ℝ) = (if P i x then 1 else 0) := by simp [hp]
      _ ≤ ∑ j ∈ s, if P j x then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun j => if P j x then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) hi
  · simp only [if_neg h]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num

/-- Markov in event form, with all pointwise conditions restricted to support. -/
lemma prob_le_expectation_div (μ : Distribution Ω) (P : Ω → Prop) (f : Ω → ℝ)
    {a : ℝ} (ha : 0 < a)
    (h0 : ∀ x, 0 < μ.weight x → 0 ≤ f x)
    (hP : ∀ x, 0 < μ.weight x → P x → a ≤ f x) :
    μ.prob P ≤ μ.expectation f / a := by
  apply (le_div_iff₀ ha).2
  rw [mul_comm, Distribution.prob_eq_expectation, ← expect_mul]
  apply expect_mono_support
  intro x hx
  by_cases hp : P x
  · simpa [hp] using hP x hx hp
  · simpa [hp] using h0 x hx

lemma markov_gt (μ : Distribution Ω) (f : Ω → ℝ) {a : ℝ} (ha : 0 < a)
    (h0 : ∀ x, 0 < μ.weight x → 0 ≤ f x) :
    μ.prob (fun x => a < f x) ≤ μ.expectation f / a :=
  prob_le_expectation_div μ _ f ha h0 (fun _ _ h => h.le)

/-- An actual normalized restriction of a finite law. -/
def condition (μ : Distribution Ω) (P : Ω → Prop) (hP : 0 < μ.prob P) : Distribution Ω where
  weight x := if P x then μ.weight x / μ.prob P else 0
  nonneg x := by
    split_ifs
    · exact div_nonneg (μ.nonneg x) hP.le
    · exact le_rfl
  total := by
    calc
      (∑ x, if P x then μ.weight x / μ.prob P else 0) =
          ∑ x, (if P x then μ.weight x else 0) / μ.prob P := by
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> simp
      _ = μ.prob P / μ.prob P := (Finset.sum_div _ _ _).symm
      _ = 1 := div_self (ne_of_gt hP)

lemma condition_pos_iff (μ : Distribution Ω) (P : Ω → Prop) (hP : 0 < μ.prob P) (x : Ω) :
    0 < (condition μ P hP).weight x ↔ P x ∧ 0 < μ.weight x := by
  change 0 < (if P x then μ.weight x / μ.prob P else 0) ↔ _
  by_cases hx : P x
  · simp only [hx, if_true, true_and]
    exact div_pos_iff_of_pos_right hP
  · simp [hx]

lemma expectation_condition (μ : Distribution Ω) (P : Ω → Prop) (hP : 0 < μ.prob P)
    (f : Ω → ℝ) :
    (condition μ P hP).expectation f =
      μ.expectation (fun x => if P x then f x else 0) / μ.prob P := by
  simp only [Distribution.expectation, condition, div_eq_mul_inv, Finset.sum_mul,
    ite_mul, zero_mul, mul_ite, mul_zero]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

lemma prob_joint_fst (μ : Distribution H) (K : H → Distribution Ω) (h : H) :
    (joint μ K).prob (fun p => p.1 = h) = μ.weight h := by
  rw [Distribution.prob_eq_expectation, expectation_joint]
  simp [Distribution.expectation, mul_ite, Distribution.total]

/-- The next-draw kernel really is conditional expectation at a positive past. -/
lemma expectation_condition_joint (μ : Distribution H) (K : H → Distribution Ω)
    (h : H) (hh : 0 < μ.weight h) (f : Ω → ℝ) :
    (condition (joint μ K) (fun p => p.1 = h) (by rw [prob_joint_fst]; exact hh)).expectation
      (fun p => f p.2) = (K h).expectation f := by
  rw [expectation_condition, prob_joint_fst, expectation_joint]
  simp only [expect_ite_const, expect_const]
  simp only [Distribution.expectation, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  exact mul_div_cancel_left₀ _ (ne_of_gt hh)

lemma history_prob_init (K : (n : ℕ) → History Ω n → Distribution Ω)
    (n : ℕ) (h : History Ω n) :
    (historyLaw K (n + 1)).prob (fun q => Fin.init q = h) = (historyLaw K n).weight h := by
  rw [Distribution.prob_eq_expectation, historyLaw_expectation_succ]
  simp only [Fin.init_snoc]
  simp [Distribution.expectation, mul_ite, Distribution.total]

/-- Conditional expectation under the complete history law, not merely under a
newly declared pair law. It is only asserted for histories of positive mass. -/
lemma history_conditional_expectation (K : (n : ℕ) → History Ω n → Distribution Ω)
    (n : ℕ) (h : History Ω n) (hh : 0 < (historyLaw K n).weight h) (f : Ω → ℝ) :
    (condition (historyLaw K (n + 1)) (fun q => Fin.init q = h)
      (by rw [history_prob_init]; exact hh)).expectation (fun q => f (q (Fin.last n))) =
      (K n h).expectation f := by
  rw [expectation_condition, history_prob_init, historyLaw_expectation_succ]
  simp only [Fin.init_snoc, Fin.snoc_last]
  simp [Distribution.expectation, mul_ite, Finset.sum_ite_irrel, ne_of_gt hh]

/-- Zero histories contribute no probability to the next level, whatever
normalized kernel was specified there. -/
lemma history_zero_extension (K : (n : ℕ) → History Ω n → Distribution Ω)
    (n : ℕ) (h : History Ω n) (hh : (historyLaw K n).weight h = 0) (x : Ω) :
    (historyLaw K (n + 1)).weight (Fin.snoc h x) = 0 := by
  rw [historyLaw_weight_snoc, hh, zero_mul]

/-- Preprocessing and then a history-dependent draw: a supportwise conditional
failure bound passes to the unconditioned law, without renormalizing success. -/
lemma prob_joint_le (μ : Distribution H) (K : H → Distribution Ω) (P : H × Ω → Prop)
    {ε : ℝ} (h : ∀ a, 0 < μ.weight a → (K a).prob (fun x => P (a, x)) ≤ ε) :
    (joint μ K).prob P ≤ ε := by
  simp_rw [Distribution.prob_eq_expectation] at h ⊢
  rw [expectation_joint, ← expect_const μ ε]
  exact expect_mono_support μ h

lemma historyLaw_pos_init (K : (n : ℕ) → History Ω n → Distribution Ω)
    (n : ℕ) (h : History Ω (n + 1)) (hh : 0 < (historyLaw K (n + 1)).weight h) :
    0 < (historyLaw K n).weight (Fin.init h) ∧
      0 < (K n (Fin.init h)).weight (h (Fin.last n)) := by
  apply (historyLaw_pos_snoc_iff K n (Fin.init h) (h (Fin.last n))).mp
  simpa only [Fin.snoc_init_self] using hh

lemma prob_bind (μ : Distribution H) (K : H → Distribution Ω) (P : Ω → Prop) :
    (bind μ K).prob P = μ.expectation (fun h => (K h).prob P) := by
  simp_rw [Distribution.prob_eq_expectation]
  exact expectation_bind μ K _

lemma prob_joint (μ : Distribution H) (K : H → Distribution Ω) (P : H × Ω → Prop) :
    (joint μ K).prob P = μ.expectation (fun h => (K h).prob (fun x => P (h, x))) := by
  simp_rw [Distribution.prob_eq_expectation]
  exact expectation_joint μ K _

lemma prob_or_le (μ : Distribution Ω) (P Q : Ω → Prop) :
    μ.prob (fun x => P x ∨ Q x) ≤ μ.prob P + μ.prob Q := by
  simp_rw [Distribution.prob_eq_expectation]
  rw [← expect_add]
  apply expect_mono
  intro x
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

lemma prob_joint_fst_event (μ : Distribution H) (K : H → Distribution Ω) (P : H → Prop) :
    (joint μ K).prob (fun p => P p.1) = μ.prob P := by
  simp_rw [Distribution.prob_eq_expectation]
  rw [expectation_joint]
  congr 1
  funext h
  exact expect_const (K h) (if P h then 1 else 0)

/-- Failed preprocessing is charged under the original law. Conditional bounds
are needed only at passing positive histories, not after final success. -/
lemma two_stage_failure_le (μ : Distribution H) (K : H → Distribution Ω)
    (good : H → Prop) (P : H × Ω → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a, 0 < μ.weight a → good a → (K a).prob (fun x => P (a, x)) ≤ ε) :
    (joint μ K).prob (fun p => ¬good p.1 ∨ P p) ≤ μ.prob (fun a => ¬good a) + ε := by
  rw [prob_joint, Distribution.prob_eq_expectation, ← expect_const μ ε, ← expect_add]
  apply expect_mono_support
  intro a ha
  by_cases hg : good a
  · simpa only [hg, not_true_eq_false, false_or, if_false, zero_add] using h a ha hg
  · have hp := (K a).prob_le_one (fun x => ¬good a ∨ P (a, x))
    simpa only [hg, not_false_eq_true, if_true] using hp.trans (le_add_of_nonneg_right hε)

lemma exists_positive_outside (μ : Distribution Ω) (P : Ω → Prop) (h : μ.prob P < 1) :
    ∃ x, 0 < μ.weight x ∧ ¬P x := by
  by_contra hn
  have hz : μ.prob (fun x => ¬P x) = 0 := μ.prob_eq_zero_of_support _ (by
    intro x hx hP
    exact hn ⟨x, hx, hP⟩)
  rw [prob_compl] at hz
  linarith

/-- Changing kernels at zero-mass pasts does not change the joint law. -/
lemma joint_congr_support (μ : Distribution H) (K L : H → Distribution Ω)
    (h : ∀ a, 0 < μ.weight a → K a = L a) : joint μ K = joint μ L := by
  apply distribution_ext
  intro p
  change μ.weight p.1 * (K p.1).weight p.2 = μ.weight p.1 * (L p.1).weight p.2
  by_cases hp : 0 < μ.weight p.1
  · rw [h p.1 hp]
  · have hz : μ.weight p.1 = 0 := le_antisymm (le_of_not_gt hp) (μ.nonneg p.1)
    simp only [hz, zero_mul]

/-- An arbitrary normalized fallback at unreachable histories is invisible. -/
lemma historyLaw_congr_reachable
    (K L : (n : ℕ) → History Ω n → Distribution Ω) (n : ℕ)
    (h : ∀ t < n, ∀ a, 0 < (historyLaw K t).weight a → K t a = L t a) :
    historyLaw K n = historyLaw L n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [historyLaw, historyLaw, ← ih (fun t ht => h t (Nat.lt_trans ht (Nat.lt_succ_self n))),
      joint_congr_support (historyLaw K n) (K n) (L n) (h n (Nat.lt_succ_self n))]

end StarWindowFiniteKernel
