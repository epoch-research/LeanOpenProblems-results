import FormalConjecturesUtil

namespace Erdos184.PL
open SimpleGraph
open scoped BigOperators

/-- Edges of a word of vertices, counted with their multiplicities. -/
def ledges {V : Type*} : List V → Multiset (Sym2 V)
  | x :: y :: xs => {s(x,y)} + ledges (y :: xs)
  | _ => 0

def opts {α : Type*} (x : Option α) : Multiset α := x.toList

/-- Includes two equal ends for a one-letter word. -/
def lends {V : Type*} (p : List V) : Multiset V := opts p.head? + opts p.getLast?

def valid {V : Type*} (p : List V) : Prop := p ≠ [] ∧ p.Nodup

def sumEdges {V : Type*} {n : ℕ} (F : Fin n → List V) : Multiset (Sym2 V) := ∑ i, ledges (F i)
def sumEnds {V : Type*} {n : ℕ} (F : Fin n → List V) : Multiset V := ∑ i, lends (F i)

/-- A local certificate permitting an independent rotation at either end of a path around u.
`old b` is the neighbor of u on the arm out to end b, if the arm exists. -/
structure SwitchData {V : Type*} (u : V) (p : List V) where
  term : Bool → V
  old : Bool → Option V
  end_eq : lends p = ∑ b, ({term b} : Multiset V)
  old_edges : (∑ b, (opts (old b)).map (fun w => s(u,w))) ≤ ledges p
  not_loop : ∀ b, old b ≠ some u
  switch : ∀ (B : Finset Bool), (∀ b ∈ B, term b ≠ u) →
    (B.filter (fun b => (old b).isNone)).card ≤ 1 →
    ∃ q, valid q ∧
      ledges q + (∑ b ∈ B, (opts (old b)).map (fun w => s(u,w))) =
        ledges p + ∑ b ∈ B, ({s(u,term b)} : Multiset (Sym2 V)) ∧
      lends q + (∑ b ∈ B, ({term b} : Multiset V)) =
        lends p + ∑ b ∈ B, ({(old b).getD u} : Multiset V)

def HasSwitch.{u} : Prop := ∀ {V : Type u} (u : V) (p : List V), valid p → Nonempty (SwitchData u p)

/-- One-edge transfer, stated as a predicate so that the outer scheduling argument
is independent of the rotation construction. -/
def TransferProperty.{u} : Prop := ∀ {V : Type u} [Fintype V] {n : ℕ} (F : Fin n → List V)
    (u v : V), u ≠ v → (∀ i, valid (F i)) → (sumEdges F).Nodup →
    s(u,v) ∉ sumEdges F → (∀ w, w ∈ sumEnds F) →
    ∃ F' : Fin n → List V, (∀ i, valid (F' i)) ∧
      sumEdges F' = sumEdges F + {s(u,v)} ∧ sumEnds F' + {v} = sumEnds F + {u}

end Erdos184.PL
