import FormalConjecturesUtil

/-! # Finite labelled cycle partitions

A graph supported on a finite set of natural-number labels is represented by
its unordered edge set. A cycle is specified in cyclic vertex order. `Bound`
counts pieces in a pairwise edge-disjoint partition, not an overlapping cover.
-/

namespace CyclePartition

abbrev Vertices := Finset ℕ
abbrev Edges := Finset (Sym2 ℕ)

/-- Edge list of a vertex list, defined without wraparound. -/
def links : List ℕ → List (Sym2 ℕ)
  | a :: b :: l => s(a,b) :: links (b :: l)
  | _ => []

@[simp] theorem links_nil : links [] = [] := rfl
@[simp] theorem links_singleton (a : ℕ) : links [a] = [] := rfl
@[simp] theorem links_cons_cons (a b : ℕ) (l : List ℕ) :
    links (a :: b :: l) = s(a,b) :: links (b :: l) := rfl

def pathEdges (l : List ℕ) : Edges := (links l).toFinset

def cycleEdges (a : ℕ) (l : List ℕ) : Edges := pathEdges ((a :: l) ++ [a])

def Legal (p : Edges) : Prop := p.card = 1 ∨
  ∃ a l, (a :: l).Nodup ∧ 2 ≤ l.length ∧ p = cycleEdges a l

def On (S : Vertices) (E : Edges) : Prop :=
  ∀ ⦃x y : ℕ⦄, s(x,y) ∈ E → x ≠ y ∧ x ∈ S ∧ y ∈ S

/-- List-based representation of a partition of a finite edge set. -/
def Splits (E : Edges) (ps : List Edges) : Prop :=
  ps.Pairwise Disjoint ∧ (∀ e, e ∈ E ↔ ∃ p ∈ ps, e ∈ p)

def Bound (E : Edges) (t : ℕ) : Prop :=
  ∃ ps, Splits E ps ∧ (∀ p ∈ ps, Legal p) ∧ ps.length ≤ t

/-- The part of the given edges inside a vertex set. -/
noncomputable def ins (S : Vertices) (E : Edges) : Edges :=
  open scoped Classical in E.filter fun e => ∀ x ∈ e, x ∈ S

/-- Edges from one specified vertex set to another. -/
noncomputable def cross (S T : Vertices) (E : Edges) : Edges :=
  open scoped Classical in E.filter fun e => ∃ x ∈ S, ∃ y ∈ T, e = s(x,y)

/-- Edge expansion in a part (cuts use only edges inside that part). -/
def Expands (Q : Vertices) (E : Edges) (s : ℝ) : Prop := ∀ A ⊆ Q,
  s * min (A.card : ℝ) ((Q \ A).card : ℝ) ≤ ((cross A (Q \ A) E).card : ℝ)

end CyclePartition
