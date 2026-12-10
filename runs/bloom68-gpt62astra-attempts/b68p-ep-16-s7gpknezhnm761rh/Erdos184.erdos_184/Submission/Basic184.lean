import FormalConjecturesUtil

/-! Finite undirected edge sets and lists representing ordinary paths and cycles. -/
namespace EG184
universe u
variable {V : Type u}
set_option linter.style.openClassical false
open scoped Classical

/-- The edges in vertex-list order (vertices may repeat). -/
def lineEdges : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | x :: y :: t => s(x,y) :: lineEdges (y :: t)

noncomputable def edgeListSet (p : List V) : Finset (Sym2 V) := (lineEdges p).toFinset

def On (E : Finset (Sym2 V)) (U : Finset V) : Prop :=
  ∀ x y, s(x,y) ∈ E → x ∈ U ∧ y ∈ U ∧ x ≠ y

noncomputable def nb (E : Finset (Sym2 V)) (U : Finset V) (x : V) : Finset V :=
  U.filter fun y => s(x,y) ∈ E

def CycleSet (B : Finset (Sym2 V)) : Prop :=
  ∃ (x : V) (t : List V), (x :: t).Nodup ∧ 2 ≤ t.length ∧ B = edgeListSet (x :: (t ++ [x]))

def Piece (B : Finset (Sym2 V)) : Prop := (∃ e, B = {e}) ∨ CycleSet B

noncomputable def used (D : List (Finset (Sym2 V))) : Finset (Sym2 V) := D.toFinset.biUnion id

structure Packing (D : List (Finset (Sym2 V))) (E : Finset (Sym2 V)) : Prop where
  sub : ∀ B ∈ D, B ⊆ E
  piece : ∀ B ∈ D, Piece B
  disj : D.Pairwise Disjoint

/-- Peeling with constants uniform in the ambient type. -/
def Peel.{v} : Prop := ∃ C t₀ : ℕ, 0 < C ∧ ∀ {V : Type v} [Fintype V] (t : ℕ) (U S : Finset V)
    (E : Finset (Sym2 V)), t₀ ≤ t → t^1000 ≤ U.card → U.card ≤ 2*t^1000 →
    On E U → S ⊆ U → U.card ≤ 4 * S.card → (∀ x ∈ S, t^999 ≤ (nb E U x).card) →
    ∃ (D : List (Finset (Sym2 V))) (A : Finset V), Packing D E ∧ A ⊆ S ∧
      U.card ≤ C * A.card ∧ D.length ≤ C * U.card ∧
      ∀ x ∈ A, ∀ y, s(x,y) ∈ E → s(x,y) ∈ used D

end EG184
