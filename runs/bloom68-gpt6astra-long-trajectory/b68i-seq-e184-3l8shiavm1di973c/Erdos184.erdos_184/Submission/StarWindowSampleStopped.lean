import Submission.StarWindowSampleLaw

/-! # Stopping a finite experiment without conditioning or renormalizing

The first coordinate always has its original law. At a failed prefix the next
coordinate is `none`; at a passing prefix it is an ordinary draw from that
prefix's actual kernel, tagged with the prefix. The successful-prefix subtype
only indexes the kernels: its weights are NEVER normalized or used as a law.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSample
open FiniteLaw StarWindowFiniteKernel
variable {A : Type*} [Fintype A]

lemma probability_map {B : Type*} [Fintype B] (mu : Distribution A) (f : A → B) (E : B → Prop) :
    (mu.map f).prob E = mu.prob (fun a => E (f a)) := by
  simp only [Distribution.prob_eq_expectation, Distribution.expectation_map]

/-- Add positive support to a prefix test without paying any extra failure. -/
lemma supported_failure (mu : Distribution A) (good : A → Prop) :
    mu.prob (fun a => ¬(0 < mu.weight a ∧ good a)) = mu.prob (fun a => ¬good a) := by
  apply le_antisymm
  · exact prob_mono_support mu (fun a ha hn hgood => hn ⟨ha,hgood⟩)
  · exact prob_mono mu (fun _ hn hgood => hn hgood.2)

variable (good : A → Prop) (B : {a // good a} → Type*) [∀ a, Fintype (B a)]

/-- `none` is a failed/stopped prefix, not rejection sampling. -/
def stoppedKernel (K : ∀ a, Distribution (B a)) (a : A) : Distribution (Option (Sigma B)) :=
  if h : good a then (K ⟨a,h⟩).map (fun b => some ⟨⟨a,h⟩,b⟩)
  else Distribution.pointMass none

/-- The complete original prefix is retained, even on stopped outcomes. -/
def stoppedLaw (mu : Distribution A) (K : ∀ a, Distribution (B a)) :
    Distribution (A × Option (Sigma B)) := joint mu (stoppedKernel good B K)

def optionalPass (pass : ∀ a, B a → Prop) : Option (Sigma B) → Prop
  | none => False
  | some x => pass x.1 x.2

lemma stopped_original_marginal (mu : Distribution A) (K : ∀ a, Distribution (B a)) (E : A → Prop) :
    (stoppedLaw good B mu K).prob (fun x => E x.1) = mu.prob E :=
  prob_joint_fst_event mu (stoppedKernel good B K) E

lemma stopped_kernel_passing (K : ∀ a, Distribution (B a)) (a : A) (ha : good a) :
    stoppedKernel good B K a = (K ⟨a,ha⟩).map (fun b => some ⟨⟨a,ha⟩,b⟩) := by
  simp [stoppedKernel,ha]

lemma stopped_kernel_failure (K : ∀ a, Distribution (B a)) (a : A) (ha : ¬good a) :
    stoppedKernel good B K a = Distribution.pointMass none := by
  simp [stoppedKernel,ha]

/-- The tag is the actual retained prefix, not a separately selected witness. -/
lemma stopped_some_support (mu : Distribution A) (K : ∀ a, Distribution (B a))
    (a : A) (b : Sigma B)
    (h : 0 < (stoppedLaw good B mu K).weight (a,some b)) :
    a = b.1.val ∧ 0 < mu.weight a ∧ 0 < (K b.1).weight b.2 := by
  have hj := (nonneg_mul_pos_iff (mu.nonneg a) ((stoppedKernel good B K a).nonneg (some b))).mp h
  by_cases ha : good a
  · rw [stopped_kernel_passing good B K a ha] at hj
    obtain ⟨v,hv,hpos⟩ := (Distribution.map_pos_iff _ _ _).mp hj.2
    have he : (⟨⟨a,ha⟩,v⟩ : Sigma B) = b := Option.some.inj hv
    cases he
    exact ⟨rfl,hj.1,hpos⟩
  · rw [stopped_kernel_failure good B K a ha] at hj
    simp [Distribution.pointMass] at hj

/-- A legitimate finite tower bound, using only passing positive prefixes. -/
theorem stopped_failure_le (mu : Distribution A) (K : ∀ a, Distribution (B a))
    (pass : ∀ a, B a → Prop) {eps : ℝ} (heps : 0 ≤ eps)
    (h : ∀ a : {a // good a}, 0 < mu.weight a.val →
      (K a).prob (fun b => ¬pass a b) ≤ eps) :
    (stoppedLaw good B mu K).prob (fun x => ¬optionalPass good B pass x.2) ≤
      mu.prob (fun a => ¬good a) + eps := by
  rw [stoppedLaw,prob_joint,Distribution.prob_eq_expectation,
    ←expect_const mu eps,←expect_add]
  apply expect_mono_support
  intro a ha
  by_cases hg : good a
  · rw [stopped_kernel_passing good B K a hg, probability_map]
    simpa only [optionalPass,hg,not_true_eq_false,if_false,zero_add] using h ⟨a,hg⟩ ha
  · rw [stopped_kernel_failure good B K a hg,Distribution.prob_pointMass]
    simpa only [optionalPass,not_false_eq_true,if_true,hg] using le_add_of_nonneg_right heps
end StarWindowSample
