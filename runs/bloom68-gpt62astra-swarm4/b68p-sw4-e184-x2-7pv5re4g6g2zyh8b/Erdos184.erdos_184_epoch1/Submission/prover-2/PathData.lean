import FormalConjecturesUtil

/-! Elementary finite-list representation for bounded-endpoint path partitions. -/
namespace Erdos184Paths

variable {V : Type*}

/-- Undirected edge multiset of a vertex sequence. -/
def edgeBag (l : List V) : Multiset (Sym2 V) :=
  ((l.zip l.tail).map Sym2.mk.uncurry : List (Sym2 V))

/-- End selected by its side flag (`false` selects the first vertex). -/
def endAt [Inhabited V] (l : List V) (b : Bool) : V :=
  if b then l.getLastD default else l.headD default

/-- Paths include singleton vertex lists as two-ended paths with no edges. -/
structure Paths (V I : Type*) where
  seq : I → List V
  ne_nil : ∀ i, seq i ≠ []
  nodup : ∀ i, (seq i).Nodup

namespace Paths
variable {I : Type*} [Fintype I]

def edges (p : Paths V I) : Multiset (Sym2 V) := ∑ i, edgeBag (p.seq i)

def ends [Inhabited V] (p : Paths V I) : Multiset V :=
  ∑ i, ({endAt (p.seq i) false} + {endAt (p.seq i) true})

end Paths
end Erdos184Paths
