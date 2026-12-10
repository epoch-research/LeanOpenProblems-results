import Submission.JobDefs

/-! Interfaces between the main-path account, the cleanup, and the size cutoff. -/

namespace EG184.Routing
universe u v

/-- All edges of the main graph and exactly the allocated links are either in
prepared jobs or are already finished pieces. -/
def MainStage {V : Type u} {I : Type v} [Fintype I] (U : Finset V) (E : Finset (Sym2 V))
    (C : I → Finset V) (H : I → Col → Finset (Sym2 V)) (B : Batch I V) (bad : Finset V)
    (lab : V → Label) (s : ℕ) : Prop :=
  open scoped Classical in
  ∃ (J : Multiset (Job I V)) (D : Multiset (List V)) (X : Finset (Sym2 V)),
    X ⊆ batchEdges B ∧ labor J + wordSum D = (mainNet E C H B bad).val + X.val ∧
    (∀ j ∈ J, Ready C lab j) ∧ J.card ≤ 3 * U.card ∧ (∀ v, (bills J).count v ≤ s^790) ∧
    (∀ p ∈ D, good p) ∧ D.card ≤ 20 * U.card

/-- Uniform conclusion given internal and interface resources at an integer scale. -/
def PreparedCase (V : Type u) (I : Type v) [Fintype I] (K : ℝ) (s : ℕ) : Prop :=
  ∀ (U : Finset V) (E : Finset (Sym2 V)) (C : I → Finset V) (H : I → Col → Finset (Sym2 V))
    (B : Batch I V) (bad : Finset V) (lab : V → Label),
    s^1000 ≤ U.card → U.card ≤ s^1001 → Fintype.card I ≤ s^2 →
    (Pairwise fun i j ↦ Disjoint (C i) (C j)) → (∀ i, C i ⊆ U) → (∀ i, s^999 ≤ (C i).card) →
    proper E → supported E U → Pools E C H s → Packed C E U B bad s → Ports B lab U.card →
    Router C H lab s → bound (incident E (scope C)) (K * U.card)

end EG184.Routing
