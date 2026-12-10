import Submission.Graph.PolynomialGraph
import Submission.Graph.ConstructionsPower

/-!
# Exact polynomial-graph counts and padding by isolated vertices

Graph maps along embeddings retain exactly the old edges. When the forbidden
graph has no isolated vertices, every copy in such a map already lies in the
image. This supplies padding to any larger `Fin n` without changing edge counts.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof

open SimpleGraph

namespace PolynomialGraph

open PolynomialSampling

variable {K : Type*} {a b d : ℕ}

/-- Tagging the two affine spaces doubles, rather than identifies, their vertices. -/
@[simp] theorem card_vertex [Fintype K] : Fintype.card (Vertex K b) = 2 * Fintype.card K ^ b := by
  simp [Vertex, two_mul]

/-- The unordered edge associated to an ordered left/right pair. -/
def edgePair (p : (Fin b → K) × (Fin b → K)) : Sym2 (Vertex K b) :=
  s(Sum.inl p.1, Sum.inr p.2)

theorem edgePair_injective : Function.Injective (edgePair (K := K) (b := b)) := by
  intro p q hpq
  simpa [edgePair, Sym2.eq_iff, Prod.ext_iff] using hpq

variable [Field K] [Fintype K]

open Classical in
/-- Each common zero contributes exactly one edge, including when the two
untagged coordinate vectors coincide. -/
theorem edgeFinset_eq_image (c : Coefficients K a (2 * b) d) :
    (graph c).edgeFinset = (zeroPairs c).image edgePair := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    cases u <;> cases v <;>
      simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, graph, adjacency,
        Finset.mem_image, edgePair]

open Classical in
/-- The edge count is the count of ordered zero pairs. -/
@[simp] theorem card_edgeFinset_eq_zeroPairs (c : Coefficients K a (2 * b) d) :
    (graph c).edgeFinset.card = (zeroPairs c).card := by
  rw [edgeFinset_eq_image]
  exact Finset.card_image_of_injective _ edgePair_injective

open Classical in
/-- The edge count is the affine common-zero count used in sampling. -/
theorem card_edgeFinset_eq_zeroSet (c : Coefficients K a (2 * b) d) :
    (graph c).edgeFinset.card = (zeroSet c).card := by
  rw [card_edgeFinset_eq_zeroPairs, zeroPairs_card]

end PolynomialGraph

namespace AlgebraicLower

/-- Isolated-vertex padding cannot create a copy of a graph without isolated
vertices. No connectedness or nonemptiness assumption is needed. -/
theorem free_map {U V W : Type*} {H : SimpleGraph U}
    (hH : ∀ v, ∃ w, H.Adj v w) {G : SimpleGraph V} (hG : H.Free G) (e : V ↪ W) :
    H.Free (G.map e) := by
  classical
  rintro ⟨f⟩
  have hmem : ∀ v : U, ∃ u : V, e u = f v := by
    intro v
    obtain ⟨w, hvw⟩ := hH v
    obtain ⟨u, u', _, hu, _⟩ := (SimpleGraph.map_adj e G _ _).mp (f.toHom.map_rel hvw)
    exact ⟨u, hu⟩
  choose g hg using hmem
  apply hG
  refine ⟨{ toHom := { toFun := g, map_rel' := ?_ }, injective' := ?_ }⟩
  · intro v w hvw
    apply (SimpleGraph.map_adj_apply (f := e)).mp
    rw [hg v, hg w]
    exact f.toHom.map_rel hvw
  · intro v w hvw
    apply f.injective
    change f v = f w
    change g v = g w at hvw
    rw [← hg v, ← hg w, hvw]

open Classical in
/-- An actual graph on `Fin n`, obtained by relabeling and adding isolated
vertices, with exactly the original number of edges. -/
theorem exists_free_graph_on_fin {U V : Type*} [Fintype V] {H : SimpleGraph U}
    (hH : ∀ v, ∃ w, H.Adj v w) {G : SimpleGraph V} (hG : H.Free G)
    {n : ℕ} (hn : Fintype.card V ≤ n) :
    ∃ G' : SimpleGraph (Fin n), H.Free G' ∧ G'.edgeFinset.card = G.edgeFinset.card := by
  let e : V ↪ Fin n := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hn)
  refine ⟨G.map e, free_map hH hG e, ?_⟩
  convert! SimpleGraph.card_edgeFinset_map e G

open Classical in
/-- The edge count of a padded graph bounds the extremal number at the new order. -/
theorem edge_count_le_extremal_of_card_le {U V : Type*} [Fintype V]
    {H : SimpleGraph U} (hH : ∀ v, ∃ w, H.Adj v w)
    {G : SimpleGraph V} (hG : H.Free G) {n : ℕ} (hn : Fintype.card V ≤ n) :
    G.edgeFinset.card ≤ extremalNumber n H := by
  obtain ⟨G', hG', hcard⟩ := exists_free_graph_on_fin hH hG hn
  simpa only [Fintype.card_fin, hcard] using card_edgeFinset_le_extremalNumber hG'

end AlgebraicLower

namespace RootedGraph

/-- Positive rooted powers of the connected, two-colored input have no isolated
vertices. This is precisely the hypothesis needed for lower-bound padding. -/
theorem power_no_isolated (F : RootedGraph) (hF : F.graph.Connected)
    (hc : F.BothColors) (hr : 0 < F.roots) {t : ℕ} (ht : 0 < t) :
    ∀ v, ∃ w, (F.power t).Adj v w := by
  have hconn := F.power_connected hF hr ht
  obtain ⟨u, _⟩ := hc 0
  let r : F.PowerVertex t := .inl ⟨0, hr⟩
  let z : F.PowerVertex t := .inr (⟨0, ht⟩, u)
  have hrz : r ≠ z := by simp [r, z]
  intro v
  by_cases hvr : v = r
  · obtain ⟨w, hw⟩ := (hconn v z).nonempty_neighborSet_left (fun h => hrz (hvr.symm.trans h))
    exact ⟨w, hw⟩
  · obtain ⟨w, hw⟩ := (hconn v r).nonempty_neighborSet_left hvr
    exact ⟨w, hw⟩

end RootedGraph

end Erdos571Proof
