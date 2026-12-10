import Submission.StarWindowBernoulliDebt
import Mathlib.Logic.Equiv.Prod

/-! # Original-product marginalization and finite sequential experiments

Restriction to a core is a marginal of the ORIGINAL product, not a law
conditioned on a passing sample. The dependent finite experiment below retains
its prefix and permits genuinely prefix-dependent outcome spaces.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSample
open FiniteLaw StarWindowFiniteKernel StarWindowBernoulli

variable {V O : Type*} [Fintype V] [DecidableEq V] [Fintype O]

lemma pi_weight_split (mu : V → Distribution O) (p : V → Prop) (z : V → O) :
    (piLaw mu).weight z =
      (piLaw (fun v : {v // p v} => mu v)).weight (fun v => z v) *
      (piLaw (fun v : {v // ¬p v} => mu v)).weight (fun v => z v) := by
  exact (Fintype.prod_subtype_mul_prod_subtype p (fun v => (mu v).weight (z v))).symm

/-- Arbitrary functions of all core coordinates have the true product marginal. -/
theorem expect_restrict (mu : V → Distribution O) (p : V → Prop)
    (f : ({v // p v} → O) → ℝ) :
    (piLaw mu).expectation (fun z => f (fun v => z v)) =
      (piLaw (fun v : {v // p v} => mu v)).expectation f := by
  let e := Equiv.piEquivPiSubtypeProd p (fun _ : V => O)
  unfold Distribution.expectation
  rw [← e.symm.sum_comp (fun z => (piLaw mu).weight z * f (fun v => z v))]
  simp only [Fintype.sum_prod_type]
  have hw (a : {v // p v} → O) (b : {v // ¬p v} → O) :
      (piLaw mu).weight (e.symm (a,b)) =
        (piLaw (fun v : {v // p v} => mu v)).weight a *
        (piLaw (fun v : {v // ¬p v} => mu v)).weight b := by
    rw [pi_weight_split mu p]
    congr 1
    · congr 1
      funext v
      simp [e, v.property]
    · congr 1
      funext v
      simp [e, v.property]
  simp only [hw]
  have hf (a : {v // p v} → O) (b : {v // ¬p v} → O) :
      (fun v : {v // p v} => e.symm (a,b) v) = a := by
    funext v
    simp [e, v.property]
  simp only [hf]
  apply Finset.sum_congr rfl
  intro a _
  rw [show (∑ b, (piLaw (fun v : {v // p v} => mu v)).weight a *
      (piLaw (fun v : {v // ¬p v} => mu v)).weight b * f a) =
      (piLaw (fun v : {v // p v} => mu v)).weight a * f a *
        ∑ b, (piLaw (fun v : {v // ¬p v} => mu v)).weight b by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring]
  rw [Distribution.total, mul_one]

/-- No selected-cardinality or later-success conditioning occurs here. -/
theorem prob_restrict (mu : V → Distribution O) (p : V → Prop)
    (E : ({v // p v} → O) → Prop) :
    (piLaw mu).prob (fun z => E (fun v => z v)) =
      (piLaw (fun v : {v // p v} => mu v)).prob E := by
  simp only [Distribution.prob_eq_expectation]
  exact expect_restrict mu p (fun z => if E z then 1 else 0)

/-- A finite dependent joint law. The outcome space can depend on the frozen
prefix (as return rosters and color-list lengths actually do). -/
def sigmaLaw {A : Type*} [Fintype A] {B : A → Type*} [∀ a, Fintype (B a)]
    (mu : Distribution A) (K : ∀ a, Distribution (B a)) : Distribution (Sigma B) where
  weight x := mu.weight x.1 * (K x.1).weight x.2
  nonneg x := mul_nonneg (mu.nonneg _) ((K _).nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ a, mu.weight a * (∑ b, (K a).weight b) := by simp only [Finset.mul_sum]
      _ = ∑ a, mu.weight a := by
        apply Finset.sum_congr rfl
        intro a _
        rw [(K a).total, mul_one]
      _ = 1 := mu.total

lemma sigmaLaw_expectation {A : Type*} [Fintype A] {B : A → Type*} [∀ a, Fintype (B a)]
    (mu : Distribution A) (K : ∀ a, Distribution (B a)) (f : Sigma B → ℝ) :
    (sigmaLaw mu K).expectation f = mu.expectation (fun a => (K a).expectation (fun b => f ⟨a,b⟩)) := by
  simp only [Distribution.expectation, sigmaLaw, Fintype.sum_sigma, Finset.mul_sum, mul_assoc]

lemma sigmaLaw_prob {A : Type*} [Fintype A] {B : A → Type*} [∀ a, Fintype (B a)]
    (mu : Distribution A) (K : ∀ a, Distribution (B a)) (E : Sigma B → Prop) :
    (sigmaLaw mu K).prob E = mu.expectation (fun a => (K a).prob (fun b => E ⟨a,b⟩)) := by
  simp only [Distribution.prob_eq_expectation, sigmaLaw_expectation]

lemma sigmaLaw_positive {A : Type*} [Fintype A] {B : A → Type*} [∀ a, Fintype (B a)]
    (mu : Distribution A) (K : ∀ a, Distribution (B a)) (a : A) (b : B a) :
    0 < (sigmaLaw mu K).weight ⟨a,b⟩ ↔ 0 < mu.weight a ∧ 0 < (K a).weight b :=
  nonneg_mul_pos_iff (mu.nonneg _) ((K _).nonneg _)

/-- The legitimate tower estimate: conditional bounds are needed only at
passing positive prefixes, never on a future-success-conditioned marginal. -/
theorem sigma_failure_le {A : Type*} [Fintype A] {B : A → Type*} [∀ a, Fintype (B a)]
    (mu : Distribution A) (K : ∀ a, Distribution (B a))
    (good : A → Prop) (pass : ∀ a, B a → Prop) {eps : ℝ} (heps : 0 ≤ eps)
    (h : ∀ a, 0 < mu.weight a → good a → (K a).prob (fun b => ¬pass a b) ≤ eps) :
    (sigmaLaw mu K).prob (fun x => ¬(good x.1 ∧ pass x.1 x.2)) ≤
      mu.prob (fun a => ¬good a) + eps := by
  rw [sigmaLaw_prob, Distribution.prob_eq_expectation, ← expect_const mu eps, ← expect_add]
  apply expect_mono_support
  intro a ha
  by_cases hg : good a
  · simpa only [hg, true_and, not_true_eq_false, if_false, zero_add] using h a ha hg
  · have hb := (K a).prob_le_one (fun b => ¬(good a ∧ pass a b))
    simpa only [hg, not_false_eq_true, if_true] using hb.trans (le_add_of_nonneg_right heps)

/-- A finite family of tests, all evaluated under one and the same law. -/
theorem all_tests_failure {A I : Type*} [Fintype A] [Fintype I]
    (mu : Distribution A) (test : I → A → Prop) (bound : I → ℝ)
    (ht : ∀ i, mu.prob (fun a => ¬test i a) ≤ bound i) :
    mu.prob (fun a => ¬∀ i, test i a) ≤ ∑ i, bound i := by
  have he : (fun a => ¬∀ i, test i a) = (fun a => ∃ i ∈ (Finset.univ : Finset I), ¬test i a) := by
    funext a
    simp
  rw [he]
  exact (prob_union_le mu Finset.univ _).trans (Finset.sum_le_sum (fun i _ => ht i))

end StarWindowSample
