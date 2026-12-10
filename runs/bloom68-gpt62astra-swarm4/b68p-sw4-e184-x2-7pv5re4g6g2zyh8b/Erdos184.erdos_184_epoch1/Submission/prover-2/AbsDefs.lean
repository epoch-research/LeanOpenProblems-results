import Submission.ClusterPartition

/-! # Interfaces for the dense cluster absorption argument -/

open SimpleGraph
open scoped Classical
namespace Erdos184Aux

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- A random sample needs to be thin on a polynomial list of predetermined sets only. -/
def ThinOn (q : ℕ) (A : Finset V) (L : Finset (Finset V)) : Prop :=
  ∀ T ∈ L, T.card < q^10 ∨ 8 * (A ∩ T).card ≤ T.card

/-- A robust short path request, avoiding a supplied set of bad vertices internally. -/
def Connector (q : ℕ) (A C : Finset V) : Prop :=
  ∀ (x y : V), x ∈ C → y ∈ C → x ≠ y → ∀ (F : Finset V), F.card ≤ q^65 →
  ∀ (J : SimpleGraph V), (∀ v, J.degree v ≤ q^62) →
    ∃ w : G.Walk x y, w.IsPath ∧ w.length ≤ q^12 ∧
      (∀ z ∈ w.support, z ∈ C) ∧ (∀ z ∈ w.support, z = x ∨ z = y ∨ z ∉ A ∧ z ∉ F) ∧
      Disjoint w.edgeSet J.edgeSet ∧ s(x,y) ∉ w.edgeSet

/-- Local linking required when a cluster contains up to `q^102` requests. -/
def Links (q : ℕ) (A C : Finset V) : Prop :=
  ∀ (k : ℕ), k ≤ q^102 → ∀ (x y : Fin k → V),
    (∀ i, x i ∈ C ∧ y i ∈ C) →
    (∀ v, (Finset.univ.filter (fun i ↦ x i = v)).card +
      (Finset.univ.filter (fun i ↦ y i = v)).card ≤ q^45) →
    ∃ w : ∀ i, G.Walk (x i) (y i),
      (∀ i, (w i).IsPath ∧ (∀ z ∈ (w i).support, z ∈ C) ∧
        (∀ z ∈ (w i).support, z = x i ∨ z = y i ∨ z ∉ A) ∧
        s(x i,y i) ∉ (w i).edgeSet) ∧ Pairwise (fun i j ↦ Disjoint (w i).edgeSet (w j).edgeSet)

end Erdos184Aux
