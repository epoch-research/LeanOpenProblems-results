import Submission.Proof.Work.PolarOuterCalls19

/-! # Geometric calls in the interleaved split/compressed induction

At a fixed pair (blue budget, sum of effective budgets), bare compressed claims are
proved before split claims, which are proved before the remaining compressed claims.
This module contains only the call signatures; in particular it does not assume that
a compressed claim follows from a split claim.  A separate geometric theorem must
produce `ReverseStep` to use this ordering.
-/

namespace Erdos1083.PolarJoint19
open PolarClaims5 PolarOuter19

/-- Both the radius and loss remain universally quantified at a lower key. A nominal
reduction for a bare compressed chart never needs to increase the blue budget. -/
structure BareCalls (m : Mode) (P B : ℕ) : Prop where
  smaller : ∀ p b t v, p ≤ b → t < p → v < b → b ≤ B → p+b < P+B → TermDone m p b t v
  promoted : ∀ t v, t < P → v < B → 0 < t+v → TermDone m P B t v
  witt : m = .neg → TermDone .witt P B 0 0

/-- Split geometric cuts may use compressed estimates at all lower keys and, at the
current key, **only bare** compressed estimates. A split claim itself cannot be
called at the same key. The `smaller` and `promoted` fields match the forward ones. -/
structure SplitGate (d e f : ℕ) : Prop where
  term : ∀ (m : Mode) (p b t v : ℕ), p ≤ b → t < p → v < b →
    (b < d ∨ b = d ∧ ((p-t)+(b-v) < (d-e)+(d-f) ∨ t=0 ∧ v=0 ∧ p+b ≤ (d-e)+(d-f))) →
    TermDone m p b t v
  smaller : ∀ d' t v, t < d' → v < d' → d' < d → SplitDone d' t v
  promoted : ∀ t v, t < d → v < d → (d-t)+(d-v) < (d-e)+(d-f) → SplitDone d t v

/-- Convenient for a radical collapse at a bare compressed root. Only a *genuine*
blue-budget drop permits this nominal reduction. -/
theorem BareCalls.lowerBlue {m : Mode} {P B : ℕ} (c : BareCalls m P B) (b : ℕ)
    (hb : b < B) (hPb : P ≤ b) (hP : 0 < P) : TermDone m P b 0 0 :=
  c.smaller P b 0 0 hPb hP (by omega) hb.le (by omega)

/-- A frequently used case: the one-sided star calls a bare compressed theorem
at nominal budgets `(d-e,d-r)`, for `0 ≤ r ≤ e`. It includes the unshifted case. -/
theorem SplitGate.starTerm {d e : ℕ} (c : SplitGate d e 0) (m : Mode)
    (he : e < d) (r : ℕ) (hr : r ≤ e) : TermDone m (d-e) (d-r) 0 0 :=
  c.term m (d-e) (d-r) 0 0 (by omega) (by omega) (by omega) (by omega)

theorem SplitGate.swapped {d e f : ℕ} (c : SplitGate d e f) : SplitGate d f e where
  term m p b t v hp ht hv h := c.term m p b t v hp ht hv (by omega)
  smaller := c.smaller
  promoted t v ht hv h := c.promoted t v ht hv (by omega)

/-- The older forward induction can provide all these geometric calls too. -/
theorem BareCalls.ofForward {m : Mode} {P B : ℕ} (c : TermCalls m P B 0 0)
    (hPB : P ≤ B) (hP : 0 < P) : BareCalls m P B where
  smaller p b t v hpb ht hv _ hlt := c.smaller p b t v hpb ht hv hlt
  promoted t v ht hv hlt := c.promoted t v ht hv (by omega)
  witt h := c.witt h P B 0 0 hPB hP (by omega)

theorem SplitGate.ofForward {d e f : ℕ} (c : SplitCalls d e f) : SplitGate d e f where
  term m p b t v hp ht hv _ := c.term m p b t v hp ht hv
  smaller := c.smaller
  promoted := c.promoted

/-- Two genuinely geometric *bare* compressed dispatches. The bill supplied here
is the proved strict-leaf result from the smaller effective-sum key. -/
abbrev BareStep (m : Mode) := ∀ P B : ℕ, P ≤ B → 2 ≤ P → BareCalls m P B →
  ∀ ε : ℝ, 0 < ε → TermBranch m P B 0 0 ε

abbrev BareSplit := ∀ d : ℕ, 2 ≤ d → SplitGate d 0 0 →
  ∀ L, 2 ≤ L → ∀ ε : ℝ, 0 < ε → SplitBranch d 0 0 L ε

abbrev PositiveSplit := ∀ d e f : ℕ, e < d → f < d → 2 ≤ d-e → 2 ≤ d-f → 0 < e →
  SplitGate d e f → ∀ L, 2 ≤ L → ∀ ε : ℝ, 0 < ε → SplitBranch d e f L ε

/-- Reverse completion for an actual compressed instance. A higher red order is
available at *fixed* blue order, and the split instance uses precisely the same key.
No compressed geometry at the same orders is a hypothesis. -/
abbrev ReverseStep (m : Mode) := ∀ P B e f : ℕ, P ≤ B → e < P → f < B →
  2 ≤ P-e → 2 ≤ B-f → 0 < e+f → SplitDone B (B-P+e) f →
  (∀ t : ℕ, e < t → t < P → TermDone m P B t f) → TermDone m P B e f

end Erdos1083.PolarJoint19
