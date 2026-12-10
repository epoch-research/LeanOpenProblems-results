import FormalConjecturesUtil

/-! Finite supported edge sets, oriented tokens, and simple circuit partitions for the
compression step. Virtual tokens may parallel real edges during lifting. -/

namespace Erdos184.Local
open Finset
open scoped Classical
universe u v

abbrev Edges (V : Type u) := Finset (Sym2 V)

structure Bank (V : Type u) where
  verts : Finset V
  edges : Edges V

def Supported {V : Type u} (E : Edges V) (S : Finset V) : Prop :=
  ∀ x y : V, s(x,y) ∈ E → x ∈ S ∧ y ∈ S

def Loopless {V : Type u} (E : Edges V) : Prop := ∀ v : V, s(v,v) ∉ E

noncomputable def neighbors {V : Type u} (E : Edges V) (S : Finset V) (x : V) : Finset V :=
  S.filter (fun y ↦ s(x,y) ∈ E)

noncomputable def cut {V : Type u} (E : Edges V) (X Y : Finset V) : ℕ :=
  ∑ x ∈ X, (neighbors E Y x).card

def Expands {V : Type u} (E : Edges V) (S : Finset V) (a : ℕ) : Prop :=
  ∀ X ⊆ S, a * min X.card (S \ X).card ≤ cut E X (S \ X)

/-- A token has labels for its two endpoints and a mark. A true edge will use
`none`; a virtual intra-bank link will use `some i`. -/
structure Arc (V : Type u) (I : Type v) where
  src : V
  dst : V
  mark : Option I
  deriving DecidableEq

abbrev Arc.edge {V I} (e : Arc V I) : Sym2 V := s(e.src,e.dst)

inductive Chain {V : Type u} {I : Type v} : V → List (Arc V I) → V → Prop where
  | nil (v : V) : Chain v [] v
  | cons {x y : V} (a : Arc V I) {l : List (Arc V I)} (hx : a.dst = x)
      (h : Chain x l y) : Chain a.src (a::l) y

def Circuit {V I} (l : List (Arc V I)) : Prop := l ≠ [] ∧ (∃ v, Chain v l v) ∧ (l.map Arc.src).Nodup

/-- The ordered vertex list of a path with specified last vertex. -/
abbrev points {V I} (l : List (Arc V I)) (y : V) := l.map Arc.src ++ [y]

/-- Consecutive endpoint pairs on a cyclically ordered vertex list. -/
def cycEdges {V : Type u} (l : List V) : List (Sym2 V) :=
  l.zipWith (fun a b ↦ s(a,b)) (l.rotate 1)

/-- A partition, with cycles represented by ordered lists of distinct vertices,
and singleton parts by their edge. -/
structure Packing {V : Type u} (E : Edges V) where
  cycles : List (List V)
  singles : Edges V
  proper : ∀ l ∈ cycles, l.Nodup ∧ 3 ≤ l.length
  eq_edges : (cycles.flatMap cycEdges : Multiset (Sym2 V)) + singles.val = E.val

abbrev Packing.size {V} {E : Edges V} (p : Packing E) := p.cycles.length + p.singles.card

end Erdos184.Local
