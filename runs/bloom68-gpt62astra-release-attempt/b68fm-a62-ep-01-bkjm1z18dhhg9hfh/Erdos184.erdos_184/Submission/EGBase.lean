import FormalConjecturesUtil

/-! Finite labelled edge sets and exact multi-set partitions into cycles and single edges. -/

namespace EG

abbrev Edge := Sym2 ℕ
abbrev Edges := Finset Edge

/-- Edges of a chain of vertices, in order. -/
def chainEdges : List ℕ → List Edge
  | a :: b :: t => s(a,b) :: chainEdges (b :: t)
  | _ => []

/-- Close a cyclic vertex word by returning to the first vertex. -/
def ringEdges : List ℕ → List Edge
  | [] => []
  | a :: t => chainEdges (a :: (t ++ [a]))

def Good (P : Multiset Edge) : Prop :=
  (∃ e, P = {e}) ∨ ∃ l : List ℕ, l.Nodup ∧ 3 ≤ l.length ∧ P = ↑(ringEdges l)

/-- An exact decomposition. Multiset equality enforces edge-disjointness. -/
def Cost (E : Multiset Edge) (k : ℕ) : Prop :=
  ∃ ps : Multiset (Multiset Edge), (∀ p ∈ ps, Good p) ∧ ps.sum = E ∧ ps.card ≤ k

def Valid (V : Finset ℕ) (E : Edges) : Prop :=
  ∀ x y, s(x,y) ∈ E → x ∈ V ∧ y ∈ V ∧ x ≠ y

noncomputable def restrict (E : Edges) (S : Finset ℕ) : Edges :=
  open scoped Classical in E.filter (fun e => ∀ x ∈ e, x ∈ S)

noncomputable def neigh (E : Edges) (x : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun y => s(x,y) ∈ E)

noncomputable def cutSize (E : Edges) (A B : Finset ℕ) : ℕ :=
  ∑ a ∈ A, (neigh E a B).card

def Expands (E : Edges) (S : Finset ℕ) (h : ℝ) : Prop :=
  ∀ X ⊆ S, 2 * X.card ≤ S.card → h * X.card ≤ cutSize E X (S \ X)

def BipartiteBound : Prop := ∀ (V : Finset ℕ) (E : Edges), Valid V E →
  (∃ A : Set ℕ, ∀ x y, s(x,y) ∈ E → (x ∈ A ↔ y ∉ A)) → Cost E.val (2 * V.card)

end EG
