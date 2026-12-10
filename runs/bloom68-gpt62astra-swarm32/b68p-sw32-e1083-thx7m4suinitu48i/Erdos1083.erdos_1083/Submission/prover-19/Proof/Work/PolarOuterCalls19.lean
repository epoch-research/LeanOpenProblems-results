import Submission.Proof.Work.PolarCanonical5
import Submission.Proof.Work.PolarFamily32

/-! # Recursive call signatures for the outer polar induction

All lower-order or lower-dimensional estimates are available at *any positive loss* and
(for split instances) *any threshold at least two*.  No induction hypothesis refers
to the same nominal dimension and effective order as the requested bound.
-/

namespace Erdos1083.PolarOuter19
open PolarClaims5 PolarForest32

/-- Conclusions simultaneous in the positive exponent loss and, on the split side,
all admissible parent clique thresholds. -/
abbrev TermDone (m : Mode) (P B e f : ℕ) := ∀ ε : ℝ, 0 < ε → TermClaim RealCanon m P B e f ε
abbrev SplitDone (d e f : ℕ) := ∀ L : ℕ, 2 ≤ L → ∀ ε : ℝ, 0 < ε → SplitClaim RealCanon d e f L ε
abbrev AllTerms (m : Mode) := ∀ P B e f : ℕ, P ≤ B → e < P → f < B → TermDone m P B e f
abbrev AllSplits := ∀ d e f : ℕ, e < d → f < d → SplitDone d e f

/-- The forest callbacks take a *proved* strict-leaf bill as input. Normally the
implementation is `fun bill => termClaim_of_forest G cuts roots bill`. A structured
precharge/quotient or a direct branch may also discharge this type. -/
abbrev TermBranch (m : Mode) (P B e f : ℕ) (ε : ℝ) :=
  DirtyBill (termFamily RealCanon m P B e f) ε → TermClaim RealCanon m P B e f ε
abbrev SplitBranch (d e f L : ℕ) (ε : ℝ) :=
  DirtyBill (splitFamily RealCanon d e f L) ε → SplitClaim RealCanon d e f L ε

/-- Higher carrier orders at fixed budgets; nominal budget drops can reset the orders.
The `.neg` mode may also call `.witt` with no comparison test: the latter is solved first. -/
structure TermCalls (m : Mode) (P B e f : ℕ) : Prop where
  smaller : ∀ p b t v, p ≤ b → t < p → v < b → p+b < P+B → TermDone m p b t v
  promoted : ∀ t v, t < P → v < B → (P-t)+(B-v) < (P-e)+(B-f) → TermDone m P B t v
  witt : m = .neg → AllTerms .witt

/-- Split clients can access BOTH compressed modes outright, all previous dimensions,
and higher orders at this dimension, simultaneously over loss and clique threshold. -/
structure SplitCalls (d e f : ℕ) : Prop where
  term : ∀ m, AllTerms m
  smaller : ∀ d' t v, t < d' → v < d' → d' < d → SplitDone d' t v
  promoted : ∀ t v, t < d → v < d → (d-t)+(d-v) < (d-e)+(d-f) → SplitDone d t v

/-- Three independently supplied compressed endpoint dispatches: a direct blue
budget-one price when red budget is at least two, a bare chart, and positive orders.
At `a=1` the actual unconditional `termClaim_a_one` is used by the induction. -/
structure TermSteps (m : Mode) : Prop where
  blue_one : ∀ P B e f, P ≤ B → e < P → f < B → 2 ≤ P-e → B-f=1 →
    TermCalls m P B e f → TermDone m P B e f
  bare : ∀ P B, P ≤ B → 2 ≤ P → TermCalls m P B 0 0 → ∀ ε : ℝ, 0 < ε → TermBranch m P B 0 0 ε
  positive : ∀ P B e f, P ≤ B → e < P → f < B → 2 ≤ P-e → 2 ≤ B-f → 0 < e+f →
    TermCalls m P B e f → ∀ ε : ℝ, 0 < ε → TermBranch m P B e f ε

/-- `positive` is needed only with positive RED order. The blue-only order is then
obtained by transposing the genuine split claim, not by a recursive call at equal order. -/
structure SplitSteps : Prop where
  bare : ∀ d, 2 ≤ d → SplitCalls d 0 0 → ∀ L, 2 ≤ L → ∀ ε : ℝ, 0 < ε → SplitBranch d 0 0 L ε
  positive : ∀ d e f, e < d → f < d → 2 ≤ d-e → 2 ≤ d-f → 0 < e → SplitCalls d e f →
    ∀ L, 2 ≤ L → ∀ ε : ℝ, 0 < ε → SplitBranch d e f L ε

/-- Direct typed interfaces for the two strict-leaf packages. These are independent
of the geometric `Steps` and need only the promoted calls (at unchanged loss/threshold). -/
abbrev TermLeafStep (m : Mode) := ∀ P B e f, P ≤ B → e < P → f < B → TermCalls m P B e f →
  ∀ ε : ℝ, 0 < ε → DirtyBill (termFamily RealCanon m P B e f) ε
abbrev SplitLeafStep := ∀ d e f, e < d → f < d → SplitCalls d e f → ∀ L, 2 ≤ L →
  ∀ ε : ℝ, 0 < ε → DirtyBill (splitFamily RealCanon d e f L) ε

end Erdos1083.PolarOuter19
