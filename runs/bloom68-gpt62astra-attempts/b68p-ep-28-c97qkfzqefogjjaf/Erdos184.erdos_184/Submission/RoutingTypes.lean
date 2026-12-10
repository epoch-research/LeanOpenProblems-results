import Submission.Classes
import Submission.Batches

/-! # Interfaces for routing disjoint path batches through a reserve -/

namespace EG.Route

variable {V : Type*}

/-- An oriented path with at least one edge, before or after imposing simplicity. -/
structure Rod (V : Type*) where
  a : V
  mid : List V
  z : V
  deriving DecidableEq

def Rod.word (p : Rod V) : List V := p.a :: (p.mid ++ [p.z])
def Rod.ends (p : Rod V) : List V := [p.a, p.z]
def Rod.rev (p : Rod V) : Rod V := ⟨p.z, p.mid.reverse, p.a⟩
def Rod.edgeList (p : Rod V) : List (Sym2 V) := links p.word

abbrev Batch (V : Type*) := List (Rod V)
abbrev Jobs (V : Type*) := List (Batch V)

def payload (bs : Jobs V) : List (Sym2 V) := bs.flatMap fun b => b.flatMap Rod.edgeList
def terminals (bs : Jobs V) : List V := bs.flatMap fun b => b.flatMap Rod.ends

/-- Every gap, including the last-to-first one, must be routable. -/
def Aligned (rel : V → V → Prop) (b : Batch V) : Prop :=
  ∀ pq ∈ b.zip (b.rotateLeft 1), rel pq.1.z pq.2.a

/-- There is no disjointness requirement on vertices from *different* batches. -/
structure Packing (W : Finset V) (F : ES V) (rel : V → V → Prop) (bs : Jobs V) : Prop where
  nonempty : ∀ b ∈ bs, b ≠ []
  nodup : ∀ b ∈ bs, (b.flatMap Rod.word).Nodup
  support : ∀ b ∈ bs, ∀ p ∈ b, ∀ v ∈ p.word, v ∈ W
  aligned : ∀ b ∈ bs, Aligned rel b
  partition : (payload bs).Perm F.toList

variable [DecidableEq V]

def Same (P : Finset (Finset V)) (x y : V) : Prop := ∃ C ∈ P, x ∈ C ∧ y ∈ C

def Rich (n : ℕ) (E : ES V) (C D : Finset V) : Prop :=
  C ≠ D ∧ (n : ℝ) ^ (1.50 : ℝ) ≤ (Classes.edgesBetween E C D).card

/-- Existence of a short chain, which is what the actual routing algorithm uses. -/
def Linked (n : ℕ) (E : ES V) (P : Finset (Finset V)) (x y : V) : Prop :=
  ∃ C ∈ P, ∃ l : List (Finset V), l.length < P.card ∧ x ∈ C ∧ y ∈ l.getLastD C ∧
    (∀ D ∈ l, D ∈ P) ∧ (C :: l).IsChain (Rich n E)

/-- A payload of pieces supported on W can spend reserve edges too, but not other
W-internal edges. Only the connector set Q (not the payload F) is counted as spent. -/
structure Routed (W : Finset V) (E F used Q : ES V) (cost : ℕ) : Prop where
  sub : Q ⊆ E \ used
  outside : Disjoint Q (inside E W)
  part : Part (F ∪ Q) cost

end EG.Route
