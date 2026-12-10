import FormalConjecturesUtil

/-! Path partitions in a fixed complete ambient graph. -/

open SimpleGraph
open scoped BigOperators

namespace Lovasz

variable {V : Type*}

/-- A nonempty simple path, kept in the complete ambient graph to avoid
transports when its set of covered edges changes. -/
structure PathPiece (V : Type*) where
  first : V
  last : V
  walk : (⊤ : SimpleGraph V).Walk first last
  simple : walk.IsPath
  nontrivial : first ≠ last

namespace PathPiece

variable [DecidableEq V]

def edgeFinset (P : PathPiece V) : Finset (Sym2 V) := P.walk.edges.toFinset

def vertexFinset (P : PathPiece V) : Finset V := P.walk.support.toFinset

end PathPiece

section Families

variable [DecidableEq V] {k : ℕ}

/-- Count endpoint occurrences, not paths through the vertex. -/
def endpointCount (P : Fin k → PathPiece V) (v : V) : ℕ :=
  ∑ i, ((if (P i).first = v then 1 else 0) +
    (if (P i).last = v then 1 else 0))

/-- The family partitions the specified edge finset. -/
def Covers (P : Fin k → PathPiece V) (S : Finset (Sym2 V)) : Prop :=
  (∀ e, e ∈ S ↔ ∃ i, e ∈ (P i).edgeFinset) ∧
  (∀ i j, i ≠ j → Disjoint (P i).edgeFinset (P j).edgeFinset)

variable [Fintype V]

lemma sum_endpointCount (P : Fin k → PathPiece V) :
    ∑ v, endpointCount P v = 2 * k := by
  unfold endpointCount
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib, eq_comm, Nat.mul_comm]

lemma twice_card_eq_of_endpoint_once (P : Fin k → PathPiece V)
    (h : ∀ v, endpointCount P v = 1) : 2 * k = Fintype.card V := by
  rw [← sum_endpointCount P]
  simp [h]

lemma card_eq_half_of_endpoint_once (P : Fin k → PathPiece V)
    (h : ∀ v, endpointCount P v = 1) : k = Fintype.card V / 2 := by
  have hc := twice_card_eq_of_endpoint_once P h
  omega

end Families

open scoped Classical in
/-- Sufficient edge-insertion property for the all-odd Lovász construction.
This is a proposition describing a lemma to be proved, not an assumption. -/
def EdgeInsertion (V : Type*) [Fintype V] : Prop :=
  ∀ (k : ℕ) (P : Fin k → PathPiece V) (G : SimpleGraph V) (u v : V),
    Covers P G.edgeFinset → ¬ G.Adj u v → u ≠ v →
    (∀ a, G.Adj u a → 0 < endpointCount P a) →
    0 < endpointCount P v →
    ∃ Q : Fin k → PathPiece V,
      Covers Q (insert s(u, v) G.edgeFinset) ∧
      ∀ x, endpointCount Q x + (if x = v then 1 else 0) =
        endpointCount P x + (if x = u then 1 else 0)

end Lovasz
