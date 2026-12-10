import Submission.OnlinePairing
import Submission.ColoredLift.LogGeometric

/-!
# Complete weighted bipartite small-cover theorem

The unconditional online pairing representation is cleaned up using the
quadratic frozen-degree theorem for proper colored lifts. For a bipartite
graph on `A ⊕ W`, this produces a genuine exact cycle-and-single-edge
partition with at most

`(OnlinePairing.cycleBudget + 1) * |W| +
   64 * ∑ a, (Nat.log2 (D a + 1) + 1)^2`

pieces, whenever `D a` bounds the original degree of `Sum.inl a`. The online
payment occurs only once, not once per degree group. Both vertex types may
be empty, and there is no cleanup-existence premise in the weighted theorem.

The module supplies both neighborhood-family and graph-input interfaces,
explicit finite-decomposition conclusions, and the uniform small-cover bound.
The decomposition predicates of the two imported libraries are definitionally
the same; the bridge below records that fact without weakening either one.
-/

namespace BipartiteProfile

open SimpleGraph
open scoped BigOperators

variable {A W V : Type*}

/-- The two libraries use precisely the same genuine cycle-or-edge predicate. -/
theorem goodPiece_iff [Fintype V] {G : SimpleGraph V} (K : G.Subgraph) :
    OnlinePairing.GoodPiece K ↔ ColoredLift.GoodPiece K := Iff.rfl

/-- Exact edge partition and cardinal budget agree, not merely edge coverage. -/
theorem paid_iff_hasDecomposition [Fintype V] (G : SimpleGraph V) (b : ℕ) :
    OnlinePairing.Paid G b ↔ ColoredLift.HasDecomposition G b := Iff.rfl

/-- Properness is literally the same incident-edge uniqueness assertion. -/
theorem properEdgeColors_iff (H : SimpleGraph A) (c : H.edgeSet → W) :
    OnlinePairing.ProperEdgeColors H c ↔ ColoredLift.ProperEdgeColoring H c := Iff.rfl

open scoped Classical in
/-- Graph-input form of the raw online split, retaining degree domination. -/
theorem exists_representation_graph [Fintype A] [Fintype W]
    (G : SimpleGraph (A ⊕ W)) (hb : OnlinePairing.BipartiteSides G) :
    ∃ (H : SimpleGraph A) (c : H.edgeSet → W) (R : SimpleGraph (A ⊕ W)),
      ColoredLift.ProperEdgeColoring H c ∧
      OnlinePairing.Paid R ((OnlinePairing.cycleBudget + 1) * Fintype.card W) ∧
      Disjoint R (ColoredLift.edgeColorGraph H c) ∧
      R ⊔ ColoredLift.edgeColorGraph H c = G ∧
      ColoredLift.edgeColorGraph H c ≤ G ∧
      ∀ a, H.degree a ≤ G.degree (.inl a) := by
  simpa only [properEdgeColors_iff, ← SimpleGraph.card_neighborSet_eq_degree,
    ← Nat.card_eq_fintype_card, OnlinePairing.bipartiteGraph_neighborFamily hb] using
    OnlinePairing.exists_representation (OnlinePairing.neighborFamily G)

open scoped Classical in
/-- Optional generic adapter: cleanup may use frozen caps on auxiliary degrees.
The concrete weighted theorems below discharge this premise unconditionally. -/
theorem paid_of_degree_cleanup [Fintype A] [Fintype W]
    (G : SimpleGraph (A ⊕ W)) (hb : OnlinePairing.BipartiteSides G)
    (D : A → ℕ) (hD : ∀ a, G.degree (.inl a) ≤ D a) (b : ℕ)
    (cleanup : ∀ (H : SimpleGraph A) (c : H.edgeSet → W),
      ColoredLift.ProperEdgeColoring H c → (∀ a, H.degree a ≤ D a) →
      ColoredLift.HasDecomposition (ColoredLift.edgeColorGraph H c) b) :
    OnlinePairing.Paid G ((OnlinePairing.cycleBudget + 1) * Fintype.card W + b) := by
  obtain ⟨H, c, R, hp, hPaid, hd, hcover, _, hdeg⟩ := exists_representation_graph G hb
  have hclean : OnlinePairing.Paid (ColoredLift.edgeColorGraph H c) b :=
    (paid_iff_hasDecomposition _ _).mpr (cleanup H c hp (fun a => (hdeg a).trans (hD a)))
  rw [← hcover]
  exact hPaid.union hclean hd

open scoped Classical in
/-- **Weighted bipartite small-cover theorem, graph input.**
The frozen caps may be arbitrarily slack. All output pieces are subgraphs of
this very `G`, and the edge partition is exact and pairwise disjoint. -/
theorem paid_of_degree_le [Fintype A] [Fintype W]
    (G : SimpleGraph (A ⊕ W)) (hb : OnlinePairing.BipartiteSides G)
    (D : A → ℕ) (hD : ∀ a, G.degree (.inl a) ≤ D a) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card W +
        64 * ∑ a, (Nat.log2 (D a + 1) + 1) ^ 2) := by
  apply paid_of_degree_cleanup G hb D hD
  intro H c hp hdeg
  simpa only [Nat.log2_eq_log_two] using
    ColoredLift.edgeColoring_decomposition_log_geometric_of_degree_le H c hp D hdeg

open scoped Classical in
/-- Use the original left degrees themselves as caps. -/
theorem paid [Fintype A] [Fintype W]
    (G : SimpleGraph (A ⊕ W)) (hb : OnlinePairing.BipartiteSides G) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card W +
        64 * ∑ a, (Nat.log2 (G.degree (.inl a) + 1) + 1) ^ 2) :=
  paid_of_degree_le G hb (fun a => G.degree (.inl a)) (fun _ => le_rfl)

/-- Neighborhood-family graphs have exactly the specified bipartite sides. -/
theorem bipartiteSides_family (N : W → Finset A) :
    OnlinePairing.BipartiteSides (OnlinePairing.bipartiteGraph N) :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

open scoped Classical in
/-- Weighted theorem for arbitrary finite neighborhood families. -/
theorem paid_family_of_degree_le [Fintype A] [Fintype W]
    (N : W → Finset A) (D : A → ℕ)
    (hD : ∀ a, (OnlinePairing.bipartiteGraph N).degree (.inl a) ≤ D a) :
    OnlinePairing.Paid (OnlinePairing.bipartiteGraph N)
      ((OnlinePairing.cycleBudget + 1) * Fintype.card W +
        64 * ∑ a, (Nat.log2 (D a + 1) + 1) ^ 2) :=
  paid_of_degree_le _ (bipartiteSides_family N) D hD

open scoped Classical in
/-- Neighborhood-family theorem with the actual original left degrees. -/
theorem paid_family [Fintype A] [Fintype W] (N : W → Finset A) :
    OnlinePairing.Paid (OnlinePairing.bipartiteGraph N)
      ((OnlinePairing.cycleBudget + 1) * Fintype.card W +
        64 * ∑ a, (Nat.log2 ((OnlinePairing.bipartiteGraph N).degree (.inl a) + 1) + 1) ^ 2) :=
  paid _ (bipartiteSides_family N)

open scoped Classical in
/-- Explicit finite output, with no packaged decomposition predicate. -/
theorem exists_decomposition_of_degree_le [Fintype A] [Fintype W]
    (G : SimpleGraph (A ⊕ W)) (hb : OnlinePairing.BipartiteSides G)
    (D : A → ℕ) (hD : ∀ a, G.degree (.inl a) ≤ D a) :
    ∃ P : Finset G.Subgraph,
      (∀ K ∈ P, (K.coe.Connected ∧ K.coe.IsRegularOfDegree 2) ∨
        K.coe.edgeFinset.card = 1) ∧
      G.IsDecomposition P ∧
      P.card ≤ (OnlinePairing.cycleBudget + 1) * Fintype.card W +
        64 * ∑ a, (Nat.log2 (D a + 1) + 1) ^ 2 :=
  paid_of_degree_le G hb D hD

open scoped Classical in
/-- The same weighted conclusion in the peer cleanup library's predicate. -/
theorem hasDecomposition_of_degree_le [Fintype A] [Fintype W]
    (G : SimpleGraph (A ⊕ W)) (hb : OnlinePairing.BipartiteSides G)
    (D : A → ℕ) (hD : ∀ a, G.degree (.inl a) ≤ D a) :
    ColoredLift.HasDecomposition G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card W +
        64 * ∑ a, (Nat.log2 (D a + 1) + 1) ^ 2) :=
  (paid_iff_hasDecomposition _ _).mp (paid_of_degree_le G hb D hD)

/-- Complete uniform small-cover theorem for a neighborhood family. -/
theorem paid_family_uniform [Fintype A] [Fintype W] (N : W → Finset A) :
    OnlinePairing.Paid (OnlinePairing.bipartiteGraph N)
      ((OnlinePairing.cycleBudget + 1) * Fintype.card W +
        100 * Fintype.card A * (Nat.log2 (Fintype.card A + 2) + 1) ^ 2) := by
  apply OnlinePairing.decomposition_of_lift_cleanup
  intro H c hp
  apply (paid_iff_hasDecomposition _ _).mpr
  simpa only [Nat.log2_eq_log_two, ColoredLift.bound] using
    ColoredLift.edgeColoring_decomposition_bound H c hp

/-- Uniform small-cover theorem for the original graph, including empty sides. -/
theorem paid_uniform [Fintype A] [Fintype W]
    (G : SimpleGraph (A ⊕ W)) (hb : OnlinePairing.BipartiteSides G) :
    OnlinePairing.Paid G
      ((OnlinePairing.cycleBudget + 1) * Fintype.card W +
        100 * Fintype.card A * (Nat.log2 (Fintype.card A + 2) + 1) ^ 2) := by
  simpa only [OnlinePairing.bipartiteGraph_neighborFamily hb] using
    paid_family_uniform (OnlinePairing.neighborFamily G)

end BipartiteProfile
