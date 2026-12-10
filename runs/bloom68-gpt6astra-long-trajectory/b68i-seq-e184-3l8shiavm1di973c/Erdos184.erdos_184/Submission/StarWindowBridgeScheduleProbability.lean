import Submission.StarWindowLocalLaw

/-! # Finite adaptive-history accounting, including unequal per-slot prices -/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowBridgeSchedule
open FiniteLaw StarWindowFiniteKernel StarWindowBridge
variable {Ω Q : Type*} [Fintype Ω] [Fintype Q]

/-- The complete-history event, not an event conditioned on future success. -/
def ever (P : Ω → Prop) {n : ℕ} (h : History Ω n) : Prop := ∃ i, P (h i)

lemma ever_snoc (P : Ω → Prop) {n : ℕ} (h : History Ω n) (x : Ω) :
    ever P (Fin.snoc h x) ↔ ever P h ∨ P x := by
  simp only [ever, Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]

/-- Each slot may pay a different deterministic price. Thus a terminal
occurring at only one slot pays ONCE, rather than once per HP chain. -/
theorem history_union_bound (K : (n : ℕ) → History Ω n → Distribution Ω)
    (P : Ω → Prop) (n : ℕ) (price : ℕ → ℝ)
    (hprice : ∀ j < n, ∀ h, 0 < (historyLaw K j).weight h → (K j h).prob P ≤ price j) :
    (historyLaw K n).prob (ever P) ≤ ∑ j ∈ Finset.range n, price j := by
  induction n with
  | zero => simp [historyLaw, ever, Distribution.prob_pointMass]
  | succ n ih =>
    rw [historyLaw, prob_map]
    simp only [ever_snoc]
    apply (prob_or_le (joint (historyLaw K n) (K n)) _ _).trans
    rw [prob_joint_fst_event, Finset.sum_range_succ]
    exact add_le_add (ih (fun j hj => hprice j (Nat.lt_succ_of_lt hj)))
      (prob_joint_le _ _ _ (hprice n (Nat.lt_succ_self n)))

/-- Retain the complete HP state and a history of its ACTUAL supported length.
The varying history length is finite; no padding or future selection is needed. -/
def sigmaJoint {X : Q → Type*} [∀ q, Fintype (X q)]
    (μ : Distribution Q) (K : (q : Q) → Distribution (X q)) : Distribution (Sigma X) where
  weight z := μ.weight z.1 * (K z.1).weight z.2
  nonneg z := mul_nonneg (μ.nonneg _) ((K _).nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum]
    calc
      (∑ q, μ.weight q * ∑ x, (K q).weight x) = ∑ q, μ.weight q := by
        apply Finset.sum_congr rfl
        intro q _
        rw [(K q).total, mul_one]
      _ = 1 := μ.total

lemma sigmaJoint_pos {X : Q → Type*} [∀ q, Fintype (X q)]
    (μ : Distribution Q) (K : (q : Q) → Distribution (X q)) (z : Sigma X) :
    0 < (sigmaJoint μ K).weight z ↔ 0 < μ.weight z.1 ∧ 0 < (K z.1).weight z.2 :=
  nonneg_mul_pos_iff (μ.nonneg _) ((K _).nonneg _)

lemma sigmaJoint_prob {X : Q → Type*} [∀ q, Fintype (X q)]
    (μ : Distribution Q) (K : (q : Q) → Distribution (X q)) (P : Sigma X → Prop) :
    (sigmaJoint μ K).prob P = μ.expectation (fun q => (K q).prob (fun x => P ⟨q,x⟩)) := by
  simp only [Distribution.prob, Distribution.expectation, sigmaJoint, Fintype.sum_sigma,
    Finset.mul_sum, mul_ite, mul_zero]

lemma sigmaJoint_prob_le {X : Q → Type*} [∀ q, Fintype (X q)]
    (μ : Distribution Q) (K : (q : Q) → Distribution (X q)) (P : Sigma X → Prop)
    {c : ℝ} (h : ∀ q, 0 < μ.weight q → (K q).prob (fun x => P ⟨q,x⟩) ≤ c) :
    (sigmaJoint μ K).prob P ≤ c := by
  rw [sigmaJoint_prob, ← expect_const μ c]
  exact expect_mono_support μ h

lemma sigmaJoint_fst {X : Q → Type*} [∀ q, Fintype (X q)]
    (μ : Distribution Q) (K : (q : Q) → Distribution (X q)) (P : Q → Prop) :
    (sigmaJoint μ K).prob (fun z => P z.1) = μ.prob P := by
  rw [sigmaJoint_prob, Distribution.prob_eq_expectation]
  congr 1
  funext q
  rw [Distribution.prob_eq_expectation]
  exact expect_const (K q) (if P q then 1 else 0)

/-- Only zero-mass atoms are changed when pointwise matrix hypotheses require
sanitization. All actual inclusion probabilities remain unchanged. -/
def sanitizeGraph {V : Type*} (μ : Distribution Ω) (J : Ω → SimpleGraph V) (ω : Ω) :
    SimpleGraph V := if 0 < μ.weight ω then J ω else ⊥

lemma sanitizeGraph_prob {V : Type*} (μ : Distribution Ω) (J : Ω → SimpleGraph V) (a b : V) :
    μ.prob (fun ω => (sanitizeGraph μ J ω).Adj a b) = μ.prob (fun ω => (J ω).Adj a b) := by
  apply le_antisymm <;> apply prob_mono_support <;> intro ω hω he
  · simpa only [sanitizeGraph, if_pos hω] using he
  · simpa only [sanitizeGraph, if_pos hω] using he

end StarWindowBridgeSchedule
