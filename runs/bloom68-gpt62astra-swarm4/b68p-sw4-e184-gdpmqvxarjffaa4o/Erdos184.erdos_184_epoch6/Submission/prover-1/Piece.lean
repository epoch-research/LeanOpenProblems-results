import FormalConjecturesUtil

/-! # Lists of cycle and edge pieces in a finite graph -/

namespace EG184

open SimpleGraph

/-- The pieces used in an edge partition of a graph. -/
inductive Piece {V : Type*} (G : SimpleGraph V) : Type _ where
  | single {u v : V} (h : G.Adj u v) : Piece G
  | cycle {v : V} (w : G.Walk v v) (hw : w.IsCycle) : Piece G

open scoped Classical in
noncomputable def Piece.edges {V : Type*} {G : SimpleGraph V} : Piece G → Finset (Sym2 V)
  | .single (u := u) (v := v) _ => {s(u,v)}
  | .cycle w _ => w.edges.toFinset

@[simp] theorem Piece.edges_single {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : (Piece.single h).edges = {s(u,v)} := rfl

open scoped Classical in
@[simp] theorem Piece.edges_cycle {V : Type*} {G : SimpleGraph V} {v : V}
    (w : G.Walk v v) (hw : w.IsCycle) : (Piece.cycle w hw).edges = w.edges.toFinset := rfl

/-- Edge-disjointness, including across different occurrences in the list. -/
def IsPack {V : Type*} {G : SimpleGraph V} (L : List (Piece G)) : Prop :=
  L.Pairwise (fun p q => Disjoint p.edges q.edges)

open scoped Classical in
/-- All edges of all pieces in a list. -/
noncomputable def covered {V : Type*} {G : SimpleGraph V} (L : List (Piece G)) : Finset (Sym2 V) :=
  L.toFinset.biUnion Piece.edges

@[simp] theorem mem_covered {V : Type*} {G : SimpleGraph V} {L : List (Piece G)} {e : Sym2 V} :
    e ∈ covered L ↔ ∃ p ∈ L, e ∈ p.edges := by
  classical
  simp [covered]

@[simp] theorem covered_nil {V : Type*} {G : SimpleGraph V} : covered ([] : List (Piece G)) = ∅ := by ext; simp

open scoped Classical in
@[simp] theorem covered_cons {V : Type*} {G : SimpleGraph V} (p : Piece G) (L : List (Piece G)) :
    covered (p :: L) = p.edges ∪ covered L := by classical ext; simp

open scoped Classical in
@[simp] theorem covered_append {V : Type*} {G : SimpleGraph V} (L M : List (Piece G)) :
    covered (L ++ M) = covered L ∪ covered M := by classical ext; simp; grind

@[simp] theorem isPack_nil {V : Type*} {G : SimpleGraph V} : IsPack ([] : List (Piece G)) := .nil

@[simp] theorem isPack_cons {V : Type*} {G : SimpleGraph V} {p : Piece G} {L : List (Piece G)} :
    IsPack (p :: L) ↔ Disjoint p.edges (covered L) ∧ IsPack L := by
  classical
  simp only [IsPack, List.pairwise_cons, Finset.disjoint_left, mem_covered]
  grind

@[simp] theorem isPack_append {V : Type*} {G : SimpleGraph V} {L M : List (Piece G)} :
    IsPack (L ++ M) ↔ IsPack L ∧ IsPack M ∧ Disjoint (covered L) (covered M) := by
  classical
  simp only [IsPack, List.pairwise_append, Finset.disjoint_left, mem_covered]
  grind

end EG184
