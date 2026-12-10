import Submission.Core

/-! Potentials for accounting for paths and neighboring-vertex choices across routing slots. -/
namespace EG
open Finset

def batch (P : Finset Rod) (slot : Rod → ℕ) (j : ℕ) : Finset Rod := P.filter fun p => slot p = j

def tickets (P : Finset Rod) (slot : Rod → ℕ) (opts : ℕ → Finset ℕ) : Finset (ℕ × ℕ) :=
  P.biUnion fun p => (p.tips.biUnion opts).image (fun b => (slot p,b))

noncomputable def credit (P : Finset Rod) (slot : Rod → ℕ) (d : ℕ → ℕ) (opts : ℕ → Finset ℕ) : ℝ :=
  (∑ p ∈ P, 8 / (p.level d : ℝ)) + ∑ e ∈ tickets P slot opts, 12 / (d e.2 : ℝ)

def CreditLaw : Prop := ∀ (P : Finset Rod) (slot : Rod → ℕ) (d : ℕ → ℕ) (opts : ℕ → Finset ℕ) (j : ℕ)
    (s : Step (batch P slot j) d opts j),
    (∀ p ∈ P, 6 * p.level d ≤ slot p ∧ slot p < 12 * p.level d) →
    (∀ p ∈ P, ∀ x ∈ p.tips, ∀ b ∈ opts x, d b = d x) →
    (s.k : ℝ) + credit (P \ s.Q) slot d (fun x => opts x \ s.spend x) ≤ credit P slot d opts

end EG
