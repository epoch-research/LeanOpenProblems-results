import FormalConjecturesUtil

/-!
# Finite edge-set bookkeeping

The same ambient language is used for all the packing, splitting, and contraction
arguments. Parts and banks are not required to be induced graphs.
-/

namespace Erdos184.EG

open Finset
open scoped Classical

universe u
variable {V : Type u}

abbrev Edges (V : Type u) := Finset (Sym2 V)

/-- Edge set of the sequence of consecutive unordered pairs. -/
noncomputable def walkEdges (p : List V) : Edges V :=
  ((p.zip p.tail).map (fun e ↦ s(e.1, e.2))).toFinset

/-- Edge set of a vertex sequence read cyclically. -/
noncomputable def cycleEdges (p : List V) : Edges V := walkEdges (p ++ p.take 1)

def IsPiece (A : Edges V) : Prop :=
  A.card = 1 ∨ ∃ p : List V, p.Nodup ∧ 3 ≤ p.length ∧ cycleEdges p = A

def Partitions (D : Finset (Edges V)) (E : Edges V) : Prop :=
  (D : Set (Edges V)).PairwiseDisjoint id ∧ D.biUnion id = E

def Admits (E : Edges V) (k : ℕ) : Prop :=
  ∃ D : Finset (Edges V), (∀ A ∈ D, IsPiece A) ∧ Partitions D E ∧ D.card ≤ k

noncomputable def cost (E : Edges V) : ℕ := sInf {k | Admits E k}

def Loopless (E : Edges V) : Prop := ∀ v : V, s(v,v) ∉ E

def Supported (E : Edges V) (S : Finset V) : Prop := ∀ e ∈ E, ∀ v ∈ e, v ∈ S

/-- For disjoint sides, each crossing edge has exactly one representative here. -/
noncomputable def cut (E : Edges V) (X Y : Finset V) : Finset (V × V) :=
  (X ×ˢ Y).filter fun p ↦ s(p.1, p.2) ∈ E

def Strong (E : Edges V) (S : Finset V) (a : ℕ) : Prop :=
  ∀ X ⊆ S, a * min X.card (S \ X).card ≤ (cut E X (S \ X)).card

/-- Small graph inside a bag of vertices. Multiple banks may share vertices but not edges. -/
structure Bank (V : Type u) where
  verts : Finset V
  edges : Edges V

noncomputable def bankUnion (B : List (Bank V)) : Finset V := (B.map Bank.verts).foldr (· ∪ ·) ∅
noncomputable def bankEdges (B : List (Bank V)) : Edges V := (B.map Bank.edges).foldr (· ∪ ·) ∅
def bankMass (B : List (Bank V)) : ℕ := (B.map fun b ↦ b.verts.card).sum

def BanksDisjoint (B : List (Bank V)) : Prop := B.Pairwise (fun b c ↦ Disjoint b.edges c.edges)

end Erdos184.EG
