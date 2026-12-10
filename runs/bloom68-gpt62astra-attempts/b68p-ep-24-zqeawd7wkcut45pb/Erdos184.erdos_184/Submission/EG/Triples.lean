import Submission.EG.One

namespace EG

structure Triple where
  a : ℕ
  x : ℕ
  b : ℕ
  deriving DecidableEq

def Triple.verts (t : Triple) : VSet := {t.a,t.x,t.b}
def Triple.edges (t : Triple) : Edges := {s(t.a,t.x),s(t.x,t.b)}

/-- Packets of two-edge paths from a core back to that same core. IDs index
occurrences; within a packet even the *outside middles* are disjoint. -/
structure PacketData (I : Finset Triple) (pkt : Triple → ℕ) (B : VSet) (m D : ℕ) : Prop where
  card : I.card ≤ m
  vertex_ok : ∀ t ∈ I, t.a ∈ B ∧ t.b ∈ B ∧ t.x ∉ B ∧ t.a ≠ t.b
  edge_disj : (I : Set Triple).PairwiseDisjoint Triple.edges
  load : ∀ v ∈ B, (I.filter fun t => v = t.a ∨ v = t.b).card ≤ D
  packet_size : ∀ k, (I.filter fun t => pkt t = k).card ≤ D
  packet_disj : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → pkt u = pkt v → Disjoint u.verts v.verts

/-- Close each packet cyclically with short links, spending internal edges only. -/
def CanClosePackets : Prop := ∀ (I : Finset Triple) (pkt : Triple → ℕ) (B : VSet) (E : Edges)
    (h : ℝ) (s m D len : ℕ), PacketData I pkt B m D → On B E → Expands E B h → B.card ≤ s →
    Route.Budget h s m D D 0 len → ∃ U ⊆ E, Expands (E \ U) B (3*h/4) ∧
      Cover (I.biUnion Triple.edges ∪ U) ((I.image pkt).card : ℝ)

end EG
