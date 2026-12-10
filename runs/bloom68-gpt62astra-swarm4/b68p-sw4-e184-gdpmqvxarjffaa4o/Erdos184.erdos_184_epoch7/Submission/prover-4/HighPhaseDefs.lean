import Submission.HighBase

/-! # Interfaces for high-phase auxiliary routing -/

namespace EG.High

open Finset SimpleGraph
open scoped Classical

universe u v w
variable {V : Type u} {K : Type v}

/-- Constant-label auxiliary edges, touching the active reservoir and with their
other endpoint in that same reservoir or the set of exposed terminals `T`. -/
def LocalEdge (lab : V → K) (R T : Finset V) (e : Sym2 V) : Prop :=
  (Sym2.map lab e).IsDiag ∧ (∃ z ∈ e, z ∈ R) ∧ ∀ z ∈ e, z ∈ R ∨ z ∈ T

/-- A cross-label edge in the active reservoir. -/
def CrossEdge (lab : V → K) (R : Finset V) (e : Sym2 V) : Prop :=
  ¬(Sym2.map lab e).IsDiag ∧ ∀ z ∈ e, z ∈ R

/-- Polynomial capacity for marked auxiliary edges; all router state is parametric. -/
def BatchOracle [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lab : V → K) (L : Finset K)
    (R : Finset V) (r : ℕ) (St : ℕ → Finset (Sym2 V) → Prop) : Prop :=
  ∀ {J : Type w} [Fintype J] (x y : J → V) (W : J → Finset V) (t : ℕ) (U : Finset (Sym2 V)),
    t ≤ 10 → St t U → Fintype.card J ≤ r^1038 →
    (∀ v, (univ.filter fun j => x j = v ∨ y j = v).card ≤ r^680) →
    (∀ j, (W j).card ≤ r^450) → (∀ j, lab (x j) ∈ L) → (∀ j, lab (x j) = lab (y j)) →
    ∃ A : J → Finset (Sym2 V),
      (∀ j, (fromEdgeSet (↑(A j) : Set (Sym2 V))).Reachable (x j) (y j)) ∧
      (∀ j, (↑(A j) : Set (Sym2 V)) ⊆ G.edgeSet) ∧
      (∀ j e, e ∈ A j → (Sym2.map lab e).IsDiag ∧ (∃ z ∈ e, z ∈ R)) ∧
      (∀ j v, v ∈ feet (A j) → v = x j ∨ v = y j ∨ v ∈ R \ W j) ∧
      (∀ j, Disjoint (A j) U) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      St (t+1) (U ∪ univ.biUnion A)

end EG.High
