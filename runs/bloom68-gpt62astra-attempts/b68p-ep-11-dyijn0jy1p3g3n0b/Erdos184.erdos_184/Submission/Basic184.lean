import FormalConjecturesUtil

/-! Auxiliary list representation of cycle and path partitions. -/

namespace EG184

universe u
variable {V : Type u}

/-- The consecutive unordered pairs in a word of vertices. -/
def edges : List V → List (Sym2 V)
  | a :: b :: l => s(a,b) :: edges (b :: l)
  | _ => []

/-- A simple closed polygon, with initial vertex repeated at its end. -/
def cycle (p : List V) : Prop :=
  ∃ (a : V) (l : List V), p = a :: (l ++ [a]) ∧ (a :: l).Nodup ∧ 2 ≤ l.length

/-- An admissible piece: singleton edge, or simple cycle. -/
def good (p : List V) : Prop := p.length = 2 ∨ cycle p

def path (p : List V) : Prop := p.Nodup ∧ 2 ≤ p.length

/-- Every input edge is counted exactly once. -/
def parts (E : Finset (Sym2 V)) (D : Multiset (List V)) : Prop :=
  D.bind (fun p ↦ (edges p : Multiset (Sym2 V))) = E.val

/-- A bound on the cost of partitioning this set of edges. -/
def bound (E : Finset (Sym2 V)) (k : ℝ) : Prop :=
  ∃ D : Multiset (List V), parts E D ∧ (∀ p ∈ D, good p) ∧ (D.card : ℝ) ≤ k

/-- A finite set of edges containing no loops. -/
def proper (E : Finset (Sym2 V)) : Prop := ∀ e ∈ E, ¬e.IsDiag

open scoped Classical in
noncomputable def adj (E : Finset (Sym2 V)) (v : V) : Finset V :=
  (E.filter (v ∈ ·)).biUnion (fun e ↦ e.toFinset.erase v)

open scoped Classical in
noncomputable def inside (E : Finset (Sym2 V)) (S : Finset V) :=
  E.filter (fun e ↦ ∀ v ∈ e, v ∈ S)

open scoped Classical in
noncomputable def incident (E : Finset (Sym2 V)) (S : Finset V) :=
  E.filter (fun e ↦ ∃ v ∈ e, v ∈ S)

open scoped Classical in
noncomputable def cut (E : Finset (Sym2 V)) (S T : Finset V) :=
  E.filter (fun e ↦ (∃ v ∈ e, v ∈ S) ∧ (∃ v ∈ e, v ∈ T))

/-- Cut expansion within a cluster. -/
def expands (E : Finset (Sym2 V)) (A : Finset V) (s : ℝ) : Prop :=
  open scoped Classical in ∀ X ⊆ A, 2 * X.card ≤ A.card →
    s * (X.card : ℝ) ≤ ((cut E X (A \ X)).card : ℝ)

end EG184
