import Mathlib

/-! Finite edge sets, edge partitions, and edge expansion used in the proof. -/
namespace EG

abbrev VSet := Finset ℕ
abbrev Edge := Sym2 ℕ
abbrev Edges := Finset Edge

/-- `E` is a simple graph supported on `S`. -/
def On (S : VSet) (E : Edges) : Prop :=
  ∀ ⦃x y : ℕ⦄, s(x,y) ∈ E → x ∈ S ∧ y ∈ S ∧ x ≠ y

open scoped Classical in
/-- Subgraph induced on `S`. -/
noncomputable def inside (E : Edges) (S : VSet) : Edges := E.filter (fun a => ∀ x ∈ a, x ∈ S)

/-- Neighbors in `T`. -/
def nbr (E : Edges) (x : ℕ) (T : VSet) := T.filter (fun y => s(x,y) ∈ E)

/-- Number of ordered edges crossing from `S` to `T`. -/
def cross (E : Edges) (S T : VSet) : ℕ := ∑ x ∈ S, (nbr E x T).card

/-- Expansion is measured *inside* the specified vertex set. -/
def Expands (E : Edges) (S : VSet) (h : ℝ) : Prop :=
  ∀ X ⊆ S, h * (min X.card (S \ X).card : ℕ) ≤ (cross E X (S \ X) : ℝ)

/-- Edge sequence of a vertex word (no closing edge). -/
def line : List ℕ → List Edge
  | x :: y :: xs => s(x,y) :: line (y :: xs)
  | _ => []

/-- Edges of a cyclically ordered list with distinguished start. -/
def ring : List ℕ → List Edge
  | [] => []
  | x :: xs => line ((x :: xs) ++ [x])

/-- A nonempty allowed atom of an edge partition. -/
def Atom (P : Edges) : Prop :=
  (∃ x y : ℕ, x ≠ y ∧ P = {s(x,y)}) ∨
    ∃ l : List ℕ, l.Nodup ∧ 3 ≤ l.length ∧ P = (ring l).toFinset

/-- Edge partition into at most `b` pieces. Uses disjoint union with multiplicities. -/
def Cover (E : Edges) (b : ℝ) : Prop :=
  ∃ D : Multiset Edges, (∀ P ∈ D, Atom P) ∧ D.bind Finset.val = E.val ∧ (D.card : ℝ) ≤ b

end EG
