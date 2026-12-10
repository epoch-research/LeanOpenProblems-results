import Submission.ClustersDefs

/-! A connector is described by a list of oriented bridge edges. The gaps before,
after, and between bridges are to be filled inside clusters through a reservoir. -/
namespace EG

def unor (b : Edge) : Edge := ed b.1 b.2

def gaps (x y : ℕ) : List Edge → List Edge
  | [] => [(x,y)]
  | b :: l => (x,b.1) :: gaps b.2 y l

abbrev Bridges := List ℕ → List Edge
abbrev Req := List ℕ × ℕ

def legs (B : Bridges) (p : List ℕ) : List Edge := gaps p.head! p.getLast! (B p)
def leg (B : Bridges) (r : Req) : Edge := (legs B r.1)[r.2]!

def requests (P : Finset (List ℕ)) (B : Bridges) : Finset Req := P.biUnion
  (fun p => (Finset.range (legs B p).length).image (fun i => (p,i)))

structure Skeleton (P : Finset (List ℕ)) (F : ES) (c : ℕ → ℕ) where
  B : Bridges
  valid : ∀ p ∈ P, ∀ b ∈ B p, unor b ∈ F
  uniqueEdges : ((P.toList.flatMap B).map unor).Nodup
  compatible : ∀ p ∈ P, ∀ d ∈ legs B p, c d.1 = c d.2

def spokes (d : Edge) (m : ℕ) : ES := if d.1 = d.2 then ∅ else {ed d.1 m, ed m d.2}

structure Links (P : Finset (List ℕ)) (B : Bridges) (E : ES) (M : VS) where
  mid : Req → ℕ
  valid : ∀ r ∈ requests P B, (leg B r).1 ≠ (leg B r).2 →
    mid r ∈ M ∧ ed (leg B r).1 (mid r) ∈ E ∧ ed (mid r) (leg B r).2 ∈ E
  separate : ((requests P B : Finset Req) : Set Req).PairwiseDisjoint
    (fun r => spokes (leg B r) (mid r))

end EG
