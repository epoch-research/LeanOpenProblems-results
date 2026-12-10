import Submission.PathPacking

/-! # Edge multisets for cycle and singleton partitions -/

namespace EG184
universe u
variable {V : Type u}

/-- The edge multiset around a strand, including its closing edge. -/
def Strand.circuit (p : Strand V) : Multiset (Sym2 V) := s(p.base,p.tip) ::ₘ p.edges

/-- An edge multiset which is a single edge or the edges of a vertex-simple circuit. -/
def GoodPiece (M : Multiset (Sym2 V)) : Prop :=
  (∃ x y : V, x ≠ y ∧ M = {s(x,y)}) ∨
    ∃ p : Strand V, p.vertices.Nodup ∧ 3 ≤ p.vertices.length ∧ M = p.circuit

/-- A partition counted with multiplicity; each physical edge is used exactly once. -/
def Packs (E : Finset (Sym2 V)) (k : ℕ) : Prop :=
  ∃ Q : List (Multiset (Sym2 V)), (∀ M ∈ Q, GoodPiece M) ∧ Q.sum = E.val ∧ Q.length ≤ k

end EG184
