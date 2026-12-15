import Submission.T.Base
noncomputable section
namespace Erdos104.T
open Erdos104 D A M W

abbrev row (P : Finset Pair) (l : V) := P.filter fun p => p.1 = l

/-- Ties in a row are broken arbitrarily. -/
structure Rows (P : Finset Pair) (x : Pair → ℝ) where
  step : Pair → Pair
  bij : Set.BijOn step ↑P ↑P
  line : ∀ p ∈ P, (step p).1 = p.1
  r : Pair → ℕ
  inj : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → r p = r q → p = q
  inc : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → r p ≤ r q → x p ≤ x q
  suc : ∀ p ∈ P, (r (step p) = r p + 1) ∨
    (r (step p) = 0 ∧ ∀ q ∈ P, p.1 = q.1 → r q ≤ r p)

variable {P : Finset Pair} {x : Pair → ℝ}

def Rows.clock (b : Rows P x) (m : ℝ) (h : 0 < m) : Clock := ⟨P,b.step,b.bij,m,h⟩

def Rows.segment (b : Rows P x) (p q : Pair) :=
  (row P p.1).filter fun u => b.r p ≤ b.r u ∧ b.r u < b.r q

def clip (a b t : ℝ) := max a (min b t)
lemma mem_row {p : Pair} {l} : p ∈ row P l ↔ p ∈ P ∧ p.1 = l := Finset.mem_filter
end Erdos104.T
