import Submission.Setup
import Submission.Cores

/-! Interfaces for the local contractions and the dense and sparse estimates. Each interface
is an ordinary proposition, with its proof given by a separate lemma. -/

namespace EG
open Finset Filter

/-- Reservoir use, with an ambient-independent degree budget. -/
def Uses (J : Edges) (L : Vert) (U : Edges) (d : ℝ) : Prop :=
  U ⊆ inside J L ∧ ∀ X x, ((nb U X x).card : ℝ) ≤ d

/-- Lift each visit to a portal by one local path between the labels of its incidences. -/
def PortalLemma : Prop := ∀ (A H O C : Vert) (J base : Edges) (lab : ℕ → ℕ) (z D B : ℕ) (a : ℝ),
  ClusterBudget A H a D B → CutDense J A a → On O base → Disjoint O (A \ H) →
  z ∉ O → C ⊆ O → (∀ b ∈ C, lab b ∈ A \ H) → (∀ x, (C.filter fun b => lab b = x).card ≤ D) →
  ∃ U, Uses J (A \ H) U (a * A.card / 10) ∧
    cost (base ∪ starEdges C lab ∪ U) ≤ cost (base ∪ starEdges C (fun _ => z))

/-- Cover paired boundary edges by closing vertex-disjoint packets of cherries. -/
def CherryLemma : Prop := ∀ (A H O : Vert) (E J : Edges) (D B : ℕ) (a : ℝ),
  ClusterBudget A H a D B → CutDense J A a → Disjoint O (A \ H) →
  (∀ x ∈ A \ H, (nb E O x).card ≤ D) →
  let L := A \ H
  let M := boundary E O L \ starEdges (oddCenters E O L) (oddLabel E L)
  ∃ U, Uses J L U (a * A.card / 10) ∧ cost (M ∪ U) ≤ 5 * A.card

/-- Cover a low-maximum-degree internal edge set by closing matching packets. -/
def MatchingLemma : Prop := ∀ (A H : Vert) (E J : Edges) (D B : ℕ) (a : ℝ),
  ClusterBudget A H a D B → CutDense J A a → On (A \ H) E → Disjoint E (inside J (A \ H)) →
  (∀ x ∈ A \ H, (nb E (A \ H) x).card ≤ D) →
  ∃ U, Uses J (A \ H) U (a * A.card / 10) ∧ cost (E ∪ U) ≤ 5 * A.card

/-- Collapse the low vertices of a single cluster to a fresh portal. -/
def CollapseLemma : Prop := ∀ (S A H : Vert) (F J : Edges) (z D B : ℕ) (a : ℝ),
  On S F → A ⊆ S → z ∉ S → ClusterBudget A H a D B → CutDense J A (2*a) →
  Disjoint F (inside J (A \ H)) → (∀ x ∈ A \ H, (nb F S x).card ≤ D) →
  let L := A \ H
  ∃ U, Uses J L U (3*a*A.card/10) ∧ cost (F ∪ U) ≤ cost (collapse F (S \ L) L z) + 10 * A.card

/-- Collapse any disjoint family of clusters, lifting partitions bottom-up. -/
def BulkLemma : Prop := ∀ (S H : Vert) (P : Finset Vert) (F J : Edges) (D B : ℕ) (a : ℝ),
  On S F → (P : Set Vert).PairwiseDisjoint id →
  (∀ A ∈ P, A ⊆ S ∧ ClusterBudget A H a D B ∧ CutDense J A (2*a) ∧
    Disjoint F (inside J (A \ H)) ∧ ∀ x ∈ A \ H, (nb F S x).card ≤ D) →
  ∃ W Q U, On W Q ∧ Q.card ≤ F.card ∧ W.card + (∑ A ∈ P, (A \ H).card) ≤ S.card + P.card ∧
    U ⊆ P.biUnion (fun A => inside J (A \ H)) ∧
    (∀ X x, ((nb U X x).card : ℝ) ≤ 3 * max a 0 * S.card / 10) ∧
    cost (F ∪ U) ≤ cost Q + 10 * (∑ A ∈ P, A.card)

/-- Subquadratic remainder after linear-cost partial packing. -/
def ApproxClaim : Prop := ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (S : Vert) (E : Edges),
  S.card = n → On S E → ∃ F ⊆ E, (F.card : ℝ) ≤ (n : ℝ) ^ (1.95 : ℝ) ∧ (cost (E \ F) : ℝ) ≤ K*n

/-- Thin edge reservoir preserving all relevant cluster cuts. -/
def ReserveClaim : Prop := ∀ᶠ n : ℕ in atTop, ∀ (S : Vert) (E : Edges) (P : Finset Vert),
  S.card = n → On S E → (P : Set Vert).PairwiseDisjoint id → P.biUnion id = S →
  (∀ A ∈ P, (n : ℝ) ^ (0.999 : ℝ) / 2 ≤ A.card ∧ CutDense E A ((n : ℝ) ^ (-0.001 : ℝ) / 2)) →
  ∃ J ⊆ E, Sparsity S J ∧ ∀ A ∈ P, CutDense J A (2*(n : ℝ)^(-0.005 : ℝ))

/-- Hereditarily edge-sparse graphs have linear cost. -/
def SparseClaim : Prop := ∃ K : ℝ, ∀ (S : Vert) (E : Edges), On S E → Sparsity S E →
    (cost E : ℝ) ≤ K*S.card

/-- A coarse general bound, for the exceptional set in the dense case. -/
def RoughClaim : Prop := ∃ K : ℝ, ∀ (S : Vert) (E : Edges), On S E →
    (cost E : ℝ) ≤ K*(S.card : ℝ)^(1.005 : ℝ)

/-- The dense minimum-degree case needed in the general recurrence. -/
def DenseClaim : Prop := ∃ K : ℝ, ∀ (S : Vert) (E : Edges), On S E →
    CoreDegree E S ((S.card : ℝ)^(0.999 : ℝ)) → (cost E : ℝ) ≤ K*S.card

end EG
