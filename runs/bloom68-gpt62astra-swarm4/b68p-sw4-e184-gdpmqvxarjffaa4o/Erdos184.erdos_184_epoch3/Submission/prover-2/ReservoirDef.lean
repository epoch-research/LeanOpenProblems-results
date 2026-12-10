import Submission.PathDef
/-! # Data for the two-reservoir path closure. -/
namespace Erdos184
open SimpleGraph Finset
variable {V K : Type*}

abbrev Cell := Bool × Fin 3

/-- A word of distinct clusters for routing an edge-disjoint path. -/
structure ClusterWord (cl : V → K) (u v : V) where
  len : ℕ
  word : Fin (len+1) → K
  inj : Function.Injective word
  left : word 0 = cl u
  right : word (Fin.last _) = cl v

/-- Cluster edge used by a jump. -/
def ClusterWord.jump {cl : V → K} {u v : V} (w : ClusterWord cl u v) (j : Fin w.len) : Sym2 K :=
  s(w.word j.castSucc, w.word j.succ)

/-- Input to the closure: paths which are monochromatic for a cell colouring and
whose edge sets are mutually disjoint. -/
structure MonoFamily (G : SimpleGraph V) (col : V → Cell) (n : ℕ) where
  p : Fin n → Piece G
  mono : ∀ i v, v ∈ (p i).walk.support → col v = col (p i).src
  disj : Pairwise fun i j ↦ Disjoint (p i).walk.edgeSet (p j).walk.edgeSet

/-- A bridge allocated to a jump; orientation here is according to the route direction. -/
structure Bridge (G : SimpleGraph V) (cl : V → K) (col : V → Cell) (half : Bool) (X Y : K) where
  u : V
  v : V
  adj : G.Adj u v
  cu : cl u = X
  cv : cl v = Y
  hu : (col u).1 = half
  hv : (col v).1 = half
  diff : (col u).2 ≠ (col v).2

def Bridge.edge {G : SimpleGraph V} {cl : V → K} {col : V → Cell} {h X Y}
    (b : Bridge G cl col h X Y) : Sym2 V := s(b.u,b.v)

open scoped Classical in
/-- Edges which could authenticate jumps requested by paths in a family. -/
noncomputable def requestEdges {G : SimpleGraph V} {col : V → Cell} {n : ℕ}
    [Fintype V] (F : MonoFamily G col n) (cl : V → K) (h : Bool) (k : Sym2 K) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ Sym2.map cl e = k ∧ ∃ i, e ∈ (F.p i).walk.edgeSet ∧ (col (F.p i).src).1 = h

/-- Two endpoint incidences for each input path; `false` denotes the starting port. -/
def EndPort {G : SimpleGraph V} {col : V → Cell} {n : ℕ}
    (F : MonoFamily G col n) (z : Fin n × Bool) : V := if z.2 then (F.p z.1).dst else (F.p z.1).src

def spokeCell (c : Cell) : Cell := (!c.1, if c.1 then c.2+1 else c.2)
end Erdos184
