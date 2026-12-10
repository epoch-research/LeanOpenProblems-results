import Submission.Basic

/-! The interfaces for grouping vertices by common neighbours and reserving
inter-group edges. All vertex sets are finite subsets of the same label set. -/
namespace EG

def pairE (E : ES) (U : VS) (c : ℕ → ℕ) (i j : ℕ) : ES :=
  (ind E U).filter (fun e => ed (c e.1) (c e.2) = ed i j)

/-- A short list of simple paths: each vertex occurs as an end at most eight times. -/
def PathsOn (P : Finset (List ℕ)) (A : VS) : Prop :=
  (∀ p ∈ P, Path p ∧ ∀ x ∈ p, x ∈ A) ∧
  (∀ x, (P.filter (fun p => x = p.head! ∨ x = p.getLast!)).card ≤ 8)

end EG
