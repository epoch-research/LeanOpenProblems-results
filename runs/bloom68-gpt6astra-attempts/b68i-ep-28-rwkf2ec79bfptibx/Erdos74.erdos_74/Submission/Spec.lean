import FormalConjecturesUtil
import Submission.Localization
import Submission.Recursion

/-!
# Erdős Problem 74

*Reference:* [erdosproblems.com/74](https://www.erdosproblems.com/74)
-/

open Filter SimpleGraph

open scoped Topology Real

namespace Erdos74

open Erdos74

universe u
variable {V : Type u}

/--
For a given subgraph `A`, this is the set of all numbers `k` such that `A` can be made
bipartite by deleting `k` edges.
-/
def SimpleGraph.edgeDistancesToBipartite {G : SimpleGraph V} (A : G.Subgraph) : Set ℕ :=
  { (E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet) (_ : IsBipartite (A.deleteEdges E).coe)}

/--
The minimum number of edges that must be deleted from a subgraph `A` to make it bipartite.
-/
noncomputable def SimpleGraph.minEdgeDistToBipartite {G : SimpleGraph V} (A : G.Subgraph) : ℕ :=
  sInf <| SimpleGraph.edgeDistancesToBipartite A

/--
For a graph `G` and a number `n`, this is the set of `minEdgeDistToBipartite A` for all
induced subgraphs `A` of `G` on `n` vertices.
-/
def SimpleGraph.subgraphEdgeDistsToBipartite (G : SimpleGraph V) (n : ℕ) : Set ℕ :=
  { (SimpleGraph.minEdgeDistToBipartite A) |
    (A : Subgraph G) (_ : A.verts.ncard = n) (_ : A.verts.Finite) }

/--
For a given graph $G$ and size $n$, this defines the smallest number $k$
such that any subgraph of $G$ on $n$ vertices can be made bipartite by deleting
at most $k$ edges.

This value is optimal because it is the maximum of `minEdgeDistToBipartite` taken
over all $n$-vertex subgraphs. This means there exists at least one $n$-vertex
subgraph that requires exactly this many edge deletions.
This is Definition 3.1 in [EHS82].

[EHS82] Erdős, P. and Hajnal, A. and Szemerédi, E.,
  *On almost bipartite large chromatic graphs* Theory and practice of combinatorics (1982), 117-123.
-/
noncomputable def SimpleGraph.maxSubgraphEdgeDistToBipartite
    (G : SimpleGraph V) (n : ℕ) : ℕ := sSup <| SimpleGraph.subgraphEdgeDistsToBipartite G n

/--
Let $f(n)\to \infty$ possibly very slowly.
Is there a graph of infinite chromatic number such that every finite subgraph on $n$
vertices can be made bipartite by deleting at most $f(n)$ edges?
-/
theorem erdos_74 : ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
    (∃ (V : Type u) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
    ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) := by
  sorry

-- TODO(firsching): add the remaining statements/comments

end Erdos74

namespace Erdos74.ProfileBridge

open Erdos74

universe u
variable {V : Type u} {G : SimpleGraph V}

lemma edgeSet_subset_pairs (A : G.Subgraph) :
    A.edgeSet ⊆ (fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts) := by
  intro e he
  induction e using Sym2.ind with
  | h v w =>
    exact ⟨(v, w), ⟨A.edge_vert he, A.edge_vert (A.adj_symm he)⟩, rfl⟩

lemma finite_edges (A : G.Subgraph) (hA : A.verts.Finite) : A.edgeSet.Finite :=
  ((hA.prod hA).image _).subset (edgeSet_subset_pairs A)

lemma ncard_edges_le_square (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard ^ 2 := by
  calc
    A.edgeSet.ncard ≤ ((fun p : V × V => s(p.1, p.2)) ''
        (A.verts ×ˢ A.verts)).ncard :=
      Set.ncard_le_ncard (edgeSet_subset_pairs A) ((hA.prod hA).image _)
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (hA.prod hA)
    _ = A.verts.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

lemma delete_all_bipartite (A : G.Subgraph) :
    (A.deleteEdges A.edgeSet).coe.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro v w h
  exact (h.2 h.1).elim

lemma distances_nonempty (A : G.Subgraph) :
    (SimpleGraph.edgeDistancesToBipartite A).Nonempty := by
  exact ⟨A.edgeSet.ncard, A.edgeSet, Set.Subset.rfl, delete_all_bipartite A, rfl⟩

/-- The natural-number supremum in the original profile is genuinely bounded. -/
lemma profile_bdd (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n ^ 2, ?_⟩
  rintro k ⟨A, hcard, hfin, rfl⟩
  have hmin : SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard :=
    Nat.sInf_le ⟨A.edgeSet, Set.Subset.rfl, delete_all_bipartite A, rfl⟩
  simpa [hcard] using hmin.trans (ncard_edges_le_square A hfin)

/-- The binary-cut cost is bounded by the profile, even when the ambient type is infinite. -/
lemma cost_le_profile (A : G.Subgraph) (hA : A.verts.Finite) :
    BipartiteProfile.cost A.coe ≤ G.maxSubgraphEdgeDistToBipartite A.verts.ncard := by
  obtain ⟨E, hE, hbi, hcard⟩ := Nat.sInf_mem (distances_nonempty A)
  calc
    BipartiteProfile.cost A.coe ≤ E.ncard :=
      BipartiteProfile.cost_subgraph_le_ncard_of_deleteEdges_bipartite A
        ((finite_edges A hA).subset hE) hbi
    _ = SimpleGraph.minEdgeDistToBipartite A := hcard
    _ ≤ G.maxSubgraphEdgeDistToBipartite A.verts.ncard :=
      le_csSup (profile_bdd G _) ⟨A, rfl, hA, rfl⟩

lemma induced_cost_le_profile (G : SimpleGraph V) (S : Set V) (hS : S.Finite) :
    BipartiteProfile.cost (G.induce S) ≤ G.maxSubgraphEdgeDistToBipartite S.ncard := by
  rw [SimpleGraph.induce_eq_coe_induce_top]
  exact cost_le_profile ((⊤ : G.Subgraph).induce S) hS

/-- Finite-color compactness transfers the finite-graph budget theorem to the original profile. -/
lemma colorable_of_profile_bound (f : ℕ → ℕ)
    (hfinite : ∀ (W : Type u) [Finite W] (H : SimpleGraph W),
      (∀ S : Set W, S.Finite → BipartiteProfile.cost (H.induce S) ≤ f S.ncard) →
        H.Colorable 3)
    (G : SimpleGraph V) (hprofile : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) :
    G.Colorable 3 := by
  classical
  apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    (F := (⊤ : SimpleGraph (Fin 3)))
  intro A hA
  letI : Finite A.verts := hA.to_subtype
  have hcol : A.coe.Colorable 3 := by
    apply hfinite A.verts A.coe
    intro S hS
    let U : Set V := Subtype.val '' S
    have hU : U.Finite := hS.image Subtype.val
    let : Finite U := hU.to_subtype
    let φ : A.coe.induce S →g G.induce U :=
      { toFun := fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
        map_rel' := fun h => A.adj_sub h }
    have hφ : Function.Injective φ := by
      intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : U => z.val) h
    calc
      BipartiteProfile.cost (A.coe.induce S) ≤ BipartiteProfile.cost (G.induce U) :=
        BipartiteProfile.cost_mono_injectiveHom φ hφ
      _ ≤ G.maxSubgraphEdgeDistToBipartite U.ncard := induced_cost_le_profile G U hU
      _ ≤ f U.ncard := hprofile U.ncard
      _ = f S.ncard := by
        rw [show U = Subtype.val '' S from rfl,
          Set.ncard_image_of_injective S Subtype.val_injective]
  exact hcol.some

end Erdos74.ProfileBridge

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨f, hf, hfinite⟩ := BipartiteProfile.exists_budget_of_localStep
    BipartiteProfile.localizationBound BipartiteProfile.localization_step
  obtain ⟨V, G, hchi, hprofile⟩ := h f hf
  have hcol : G.Colorable 3 :=
    Erdos74.ProfileBridge.colorable_of_profile_bound f hfinite G hprofile
  exact (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨3, hcol⟩) hchi
