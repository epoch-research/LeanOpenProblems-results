import FormalConjecturesUtil

/-! Basic representation of elementary paths, cycles and edge partitions used in the proofs. -/

namespace EG
open SimpleGraph
universe u
variable {V : Type u}

/-- Unoriented successive edges of a vertex sequence. -/
def links (l : List V) : List (Sym2 V) := l.zipWith (s(·, ·)) l.tail

/-- A closed circuit with distinct vertices except for the joined ends. -/
def CycleSeq (l : List V) : Prop := ∃ v t, l = v :: (t ++ [v]) ∧ (v :: t).Nodup ∧ 2 ≤ t.length

/-- Allowed lists are single-edge paths or simple circuits. -/
def Legal (l : List V) : Prop := (∃ x y, l = [x, y] ∧ x ≠ y) ∨ CycleSeq l

/-- Multiset formulation, so gluing partitions by addition requires no disjointness proofs. -/
def Part (E : Multiset (Sym2 V)) (k : ℕ) : Prop :=
  ∃ P : List (List V), (∀ p ∈ P, Legal p) ∧ (↑(P.flatMap links) : Multiset (Sym2 V)) = E ∧ P.length ≤ k

/-- The edge multiset is simple and supported on the finite vertex set `S`. -/
def On (S : Finset V) (E : Finset (Sym2 V)) : Prop := ∀ e ∈ E, ¬e.IsDiag ∧ ∀ v ∈ e, v ∈ S

end EG
