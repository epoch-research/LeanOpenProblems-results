import Submission.Kernel
import Submission.CutDefs

/-! The two parts of the relative near-dense reduction. -/

namespace EG
open SimpleGraph
universe u

/-- All but a small vertex set in a graph of large minimum degree can be settled at linear cost. -/
def NearStep : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset V) (E : Finset (Sym2 V))
    (z k : ℕ), 2 ≤ k → k ≤ z → 10000 ≤ z → z^1000 ≤ S.card → On S E →
    (∀ x ∈ S, S.card ≤ z * degreeOn (fromEdgeSet (E : Set (Sym2 V))) S x) →
    ∃ B : Finset V, ∃ F : Finset (Sym2 V), k * B.card ≤ 2 * S.card ∧ F ⊆ E ∧
      On B F ∧ Part (E \ F).val (1000 * S.card)

/-- In the near-dense reduction, only edges between rich-connected clusters remain
and enough internal edges survive in every cluster. The topology on clusters may
be chosen along with the paid-for part. -/
structure RichPacket {V : Type u} [DecidableEq V] (S : Finset V) (E : Finset (Sym2 V))
    (P : Finpartition S) (z : ℕ) where
  data : Finset (Sym2 V)
  sub : data ⊆ E
  paid : Part (E \ data).val (100 * S.card)
  graph : SimpleGraph (Finset V)
  parts : ∀ {C D}, graph.Adj C D → C ∈ P.parts ∧ D ∈ P.parts
  inside : ∀ C ∈ P.parts, CutDense (fromEdgeSet (data : Set (Sym2 V))) C (1/(4*z:ℝ))
  rich : ∀ {C D}, graph.Adj C D → S.card * z^40 ≤ cut (fromEdgeSet (data : Set (Sym2 V))) C D
  connected : ∀ {x y}, s(x,y) ∈ data → graph.Reachable (P.part x) (P.part y)

def PoorStep : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset V) (E : Finset (Sym2 V)) (z : ℕ)
    (P : Finpartition S), On S E → 10000 ≤ z → z^1000 ≤ S.card → P.parts.card ≤ 2*z →
    (∀ C ∈ P.parts, S.card ≤ 2*z*C.card) →
    (∀ C ∈ P.parts, CutDense (fromEdgeSet (E : Set (Sym2 V))) C (1/(2*z:ℝ))) →
    Nonempty (RichPacket S E P z)

/-- Close the paths on the rich-connected components and leave only the small pool. -/
def RichStep : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset V) (E : Finset (Sym2 V)) (z k : ℕ)
    (P : Finpartition S) (D : RichPacket S E P z), On S E → 2 ≤ k → k ≤ z → 10000 ≤ z →
    z^1000 ≤ S.card → P.parts.card ≤ 2*z → (∀ C ∈ P.parts, S.card ≤ 2*z*C.card) →
    ∃ B : Finset V, ∃ F : Finset (Sym2 V), k * B.card ≤ 2 * S.card ∧ F ⊆ D.data ∧
      On B F ∧ Part (D.data \ F).val (100 * S.card)

end EG
