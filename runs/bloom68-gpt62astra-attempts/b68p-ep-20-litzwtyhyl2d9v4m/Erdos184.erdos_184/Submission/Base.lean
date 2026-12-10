import FormalConjecturesUtil

/-! # Finite edge partitions and routing data -/

namespace EG184
open scoped Classical

abbrev Edges (V : Type*) := Finset (Sym2 V)

variable {V : Type*} [DecidableEq V]

/-- Undirected edges along a vertex sequence. -/
def pathEdges : List V → Edges V
  | a :: b :: r => insert s(a,b) (pathEdges (b :: r))
  | _ => ∅

def cycleEdges (p : List V) : Edges V := pathEdges (p ++ p.take 1)

/-- All endpoints of an edge set lie in the indicated vertex set, and no edge is a loop. -/
def On (E : Edges V) (K : Finset V) : Prop :=
  ∀ a b, s(a,b) ∈ E → a ∈ K ∧ b ∈ K ∧ a ≠ b

/-- Neighbors, with the available vertex set explicitly indicated. -/
def nbr (E : Edges V) (K : Finset V) (v : V) : Finset V := K.filter (fun w => s(v,w) ∈ E)

/-- Edges of E with both ends in A. -/
noncomputable def inside (E : Edges V) (A : Finset V) : Edges V := E.filter (fun e => ∀ v ∈ e, v ∈ A)

/-- Edges of E with at least one endpoint in A. -/
noncomputable def incident (E : Edges V) (A : Finset V) : Edges V := E.filter (fun e => ∃ v ∈ e, v ∈ A)

/-- Cost certificate for an edge partition. -/
inductive Pack : Edges V → ℕ → Prop
  | empty : Pack ∅ 0
  | single (a b : V) : Pack {s(a,b)} 1
  | cycle (p : List V) (hn : p.Nodup) (hl : 3 ≤ p.length) : Pack (cycleEdges p) 1
  | union {E F : Edges V} {k l : ℕ} : Pack E k → Pack F l → Disjoint E F → Pack (E ∪ F) (k+l)
  | weaken {E : Edges V} {k l : ℕ} : Pack E k → k ≤ l → Pack E l

structure PathPartition (E : Edges V) where
  paths : Finset (List V)
  simple : ∀ p ∈ paths, p.Nodup
  nontriv : ∀ p ∈ paths, 2 ≤ p.length
  covers : paths.biUnion pathEdges = E
  disj : (paths : Set (List V)).PairwiseDisjoint pathEdges

def endAt (v : V) (p : List V) : Prop := p.head? = some v ∨ p.getLast? = some v

/-- Edges whose ends are in the two indicated sets (symmetric). -/
noncomputable def between (E : Edges V) (S T : Finset V) : Edges V :=
  E.filter fun e => ∃ u ∈ S, ∃ v ∈ T, e = s(u,v)

/-- A patch split into common-neighbor classes, indexed by a small finite set. -/
structure Classes (E : Edges V) (K X : Finset V) (b : ℕ) where
  ids : Finset ℕ
  group : ℕ → Finset V
  small : ids.card ≤ b^50
  sub : ∀ i ∈ ids, group i ⊆ X
  disj : (ids : Set ℕ).PairwiseDisjoint group
  large : K.card ≤ 100 * (ids.biUnion group).card
  common : ∀ i ∈ ids, ∀ u ∈ group i, ∀ v ∈ group i, u ≠ v →
    b^750 ≤ ((nbr E (K \ ids.biUnion group) u) ∩ nbr E (K \ ids.biUnion group) v).card

/-- Uniformly distributed ports connecting the classes of a red set. -/
structure Ports {E : Edges V} {K X : Finset V} {b : ℕ} (c : Classes E K X b) where
  red : Finset V
  covered : red ⊆ c.ids.biUnion c.group
  large : K.card ≤ 10000 * red.card
  ports : Edges V
  sub : ports ⊆ inside E ((c.ids.biUnion c.group) \ red)
  degree : ∀ v, (nbr ports K v).card ≤ b^405
  enough : ∀ i ∈ c.ids, ∀ j ∈ c.ids, i ≠ j →
    min (100 * K.card) (between E (c.group i ∩ red) (c.group j ∩ red)).card ≤
      (between ports (c.group i) (c.group j)).card

end EG184
