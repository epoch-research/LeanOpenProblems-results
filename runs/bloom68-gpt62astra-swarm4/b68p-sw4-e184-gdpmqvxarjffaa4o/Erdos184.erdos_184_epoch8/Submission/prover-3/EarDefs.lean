import Submission.Kernel

/-! Elementary arcs, allowed batch schedules, and route requests. -/
namespace EG
universe u v
variable {V : Type u}

/-- Oriented, nonempty vertex sequence represented by two endpoints and a list of interior vertices. -/
structure Segment (V : Type u) where
  src : V
  mid : List V
  dst : V
  deriving DecidableEq

namespace Segment

def word (A : Segment V) := A.src :: (A.mid ++ [A.dst])
def edges (A : Segment V) := EG.links A.word
def reverse (A : Segment V) : Segment V := ⟨A.dst, A.mid.reverse, A.src⟩
def Short (A : Segment V) : Prop := A.word.Nodup ∧ A.mid.length ≤ 1
end Segment

/-- A batch of oriented ears can be closed by internal links inside disjoint clusters. -/
structure EarRing (V : Type u) (C : Type v) where
  /-- number of ears is positive -/
  n : ℕ
  pos : 0 < n
  ears : Fin n → Segment V
  /-- Region for the route *after* this ear. -/
  reg : Fin n → C

namespace EarRing
variable {C : Type v}
def succ (r : EarRing V C) (i : Fin r.n) : Fin r.n := ⟨(i.val+1)%r.n, Nat.mod_lt _ r.pos⟩
def vertices (r : EarRing V C) : List V := (List.ofFn r.ears).flatMap Segment.word
def edges (r : EarRing V C) : Multiset (Sym2 V) := ↑((List.ofFn r.ears).flatMap Segment.edges)
def Good (K : C → Finset V) (r : EarRing V C) : Prop := r.vertices.Nodup ∧
  ∀ i, (r.ears i).Short ∧ (r.ears i).dst ∈ K (r.reg i) ∧ (r.ears (r.succ i)).src ∈ K (r.reg i)
end EarRing

/-- A request for a short path. Paths within a single `batch` must have disjoint interiors and
avoid the static forbidden set `ban`. All paths are contained in the assigned `region`. -/
structure RouteJob (V : Type u) (C : Type v) where
  src : V
  dst : V
  region : C
  batch : ℕ
  ban : Finset V

end EG
