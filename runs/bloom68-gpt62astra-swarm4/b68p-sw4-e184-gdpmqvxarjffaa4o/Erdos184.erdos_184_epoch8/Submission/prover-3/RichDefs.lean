import Submission.RouteBatch
import Submission.EntranceReserve

/-! Interfaces for closing data paths through a disjoint pool. -/

namespace EG.Rich
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V]

/-- A path descriptor with two distinguished endpoints. -/
structure Frag (V : Type*) where
  src : V
  middle : List V
  dst : V
  deriving DecidableEq

def Frag.seq (p : Frag V) : List V := p.src :: (p.middle ++ [p.dst])

def Frag.stubs (p : Frag V) : List V := [p.src,p.dst]

structure FragsOn (U : Finset V) (D : Finset (Sym2 V)) where
  frags : List (Frag V)
  simple : ∀ p ∈ frags, p.seq.Nodup
  onVertices : ∀ p ∈ frags, ∀ v ∈ p.seq, v ∈ U
  edge_eq : (↑(frags.flatMap (fun p ↦ EG.links p.seq)) : Multiset (Sym2 V)) = D.val
  length_le : frags.length ≤ U.card
  stub_le : ∀ v, (frags.flatMap Frag.stubs).count v ≤ 2

/-- Pool-restricted entry stars for data path endpoints outside `B`. -/
structure Ports (G : SimpleGraph V) {S : Finset V} (P : Finpartition S) (B : Finset V) (r load : ℕ) where
  outlets : V → Finset V
  card_eq : ∀ x ∈ S \ B, (outlets x).card = r
  enters : ∀ x ∈ S \ B, ∀ y ∈ outlets x, y ∈ P.part x ∩ B ∧ G.Adj x y
  load_le : ∀ y, ((S \ B).filter fun x ↦ y ∈ outlets x).card ≤ load

variable {S B : Finset V} {G : SimpleGraph V} {P : Finpartition S} {r load : ℕ}

def Ports.edges (Q : Ports G P B r load) : Finset (Sym2 V) :=
  (S \ B).biUnion fun x ↦ EG.entranceStar x (Q.outlets x)

/-- For every eligible terminal pair, route inside a pool even after bounded edge and vertex losses. -/
def RouteOracle (G : SimpleGraph V) {S : Finset V} (P : Finpartition S) (B : Finset V)
    (R : SimpleGraph (Finset V)) (M z₀ d₀ len : ℕ) : Prop :=
  ∀ (E : Finset (Sym2 V)) (F : Finset V), E.card ≤ M → F.card ≤ z₀ →
    (∀ v, RouteBatch.edgeDegree E v ≤ d₀) →
    ∀ x ∈ B, ∀ y ∈ B, x ≠ y → R.Reachable (P.part x) (P.part y) →
      ∃ t : List V, RouteBatch.PathOK G x y len t ∧ (∀ v ∈ t, v ∈ B) ∧
        Disjoint t.toFinset F ∧ Disjoint (EG.links (x :: (t ++ [y]))).toFinset E

/-- Subset of ambient edges with BOTH ends in `B`. -/
def inner (E : Finset (Sym2 V)) (B : Finset V) : Finset (Sym2 V) :=
  E.filter fun e ↦ e.toFinset ⊆ B

end EG.Rich
