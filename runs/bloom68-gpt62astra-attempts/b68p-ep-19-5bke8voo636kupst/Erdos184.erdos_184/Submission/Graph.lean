import FormalConjecturesUtil

/-! Finite graphs with natural-number labels and vertex lists representing paths and cycles. -/
namespace EG
abbrev Vert := Finset ℕ
abbrev Edges := Finset (Sym2 ℕ)

/-- Vertex and simplicity condition for an unoriented edge set. -/
def On (S : Vert) (E : Edges) : Prop := ∀ e ∈ E, ¬e.IsDiag ∧ ∀ v ∈ e, v ∈ S

open scoped Classical in
noncomputable def inside (E : Edges) (S : Vert) : Edges := E.filter (fun e => ∀ v ∈ e, v ∈ S)

def nb (E : Edges) (S : Vert) (v : ℕ) : Vert := S.filter (fun w => s(v,w) ∈ E)

def ec (E : Edges) (X Y : Vert) : ℕ := ∑ v ∈ X, (nb E Y v).card

def CutDense (E : Edges) (S : Vert) (a : ℝ) : Prop :=
  ∀ X ⊆ S, a * X.card * (S \ X).card ≤ (ec E X (S \ X) : ℝ)

/-- Edge list, with the endpoint at the start fixed separately. -/
def steps : ℕ → List ℕ → List (Sym2 ℕ)
  | _, [] => []
  | u, v::vs => s(u,v) :: steps v vs

def pathE : List ℕ → Edges
  | [] => ∅
  | u::vs => (steps u vs).toFinset

def cycE : List ℕ → Edges
  | [] => ∅
  | u::vs => (steps u (vs ++ [u])).toFinset

/-- A single edge, or the edges of a cyclically ordered list of distinct vertices. -/
def Piece (P : Edges) : Prop := (∃ e, P = {e}) ∨ ∃ l : List ℕ,
  l.Nodup ∧ 3 ≤ l.length ∧ P = cycE l

def Part (E : Edges) (D : Finset Edges) : Prop :=
  (∀ P ∈ D, Piece P) ∧ (D : Set Edges).PairwiseDisjoint id ∧ D.biUnion id = E

/-- Minimum number of cycles and single edges. -/
noncomputable def cost (E : Edges) : ℕ := sInf {k | ∃ D, Part E D ∧ D.card = k}

end EG
