import FormalConjecturesUtil
import Submission.Compression
import Submission.Glue
import Submission.Slow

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

namespace Erdos74

variable {V : Type*} {G : SimpleGraph V}

private theorem all_edges_candidate (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) ?_⟩, rfl⟩
  intro x y h
  exact False.elim (h.2 h.1)

private theorem bound_edge_card (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  let mk : V × V → Sym2 V := fun (x,y) ↦ s(x,y)
  have sub : A.edgeSet ⊆ mk '' (A.verts ×ˢ A.verts) := by
    intro e
    induction e using Sym2.ind with | h x y =>
    intro he
    exact ⟨(x,y), ⟨A.edge_vert he, A.edge_vert he.symm⟩, rfl⟩
  have finite := (hA.prod hA).image mk
  refine ⟨finite.subset sub, (Set.ncard_le_ncard sub finite).trans ?_⟩
  exact (Set.ncard_image_le (hA.prod hA)).trans_eq Set.ncard_prod

private theorem profile_bounded (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n*n, ?_⟩
  rintro b ⟨A, hAn, hA, rfl⟩
  subst n
  exact (csInf_le (OrderBot.bddBelow _) (all_edges_candidate A)).trans (bound_edge_card A hA).2

/-- On a finite set, the profile in the question yields a two-coloring with a bounded
exceptional set of edges. -/
theorem hit_of_profile {f : ℕ → ℕ} (h : ∀ n, SimpleGraph.maxSubgraphEdgeDistToBipartite G n ≤ f n)
    (S : Finset V) : ∃ F : Finset (Sym2 V), F.card ≤ f S.card ∧ E74.Hit G S F := by
  classical
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (↑S : Set V)
  have hn : A.verts.ncard = S.card := Set.ncard_coe_finset S
  have hA : A.verts.Finite := S.finite_toSet
  have mem : SimpleGraph.minEdgeDistToBipartite A ∈
      SimpleGraph.subgraphEdgeDistsToBipartite G S.card := ⟨A, hn, hA, rfl⟩
  have bd := (le_csSup (profile_bounded G S.card) mem).trans (h S.card)
  have hmin : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.edgeDistancesToBipartite A :=
    csInf_mem ⟨_, all_edges_candidate A⟩
  obtain ⟨E, hE, ⟨c⟩, heq⟩ := hmin
  have hfin := (bound_edge_card A hA).1.subset hE
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hfin, heq]
    exact bd
  · let col (v : V) : Fin 2 := if hv : v ∈ S then c ⟨v, hv⟩ else 0
    refine ⟨col, ?_⟩
    intro x hx y hy hxy hnot
    simp only [col, dif_pos hx, dif_pos hy]
    apply c.valid
    exact ⟨⟨hx, hy, hxy⟩, by simpa using hnot⟩

/-- Finite target compactness, stated for proper colorings on finite vertex sets. -/
theorem ne_top_of_locally_colored {α : Type*} [Fintype α]
    (h : ∀ S : Finset V, ∃ c : V → α, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y) :
    G.chromaticNumber ≠ ⊤ := by
  classical
  have hom : Nonempty (G.Coloring α) := by
    apply nonempty_hom_of_forall_finite_subgraph_hom
    intro A hA
    let c := (h hA.toFinset).choose
    have hc := (h hA.toFinset).choose_spec
    exact SimpleGraph.Coloring.mk (fun v ↦ c v.val) fun {v w} hvw ↦
      hc v (hA.mem_toFinset.mpr v.2) w (hA.mem_toFinset.mpr w.2) (A.coe_adj_sub v w hvw)
  exact chromaticNumber_ne_top_iff_exists.mpr ⟨_, hom.some.colorable⟩

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨f, hf, hsmall⟩ := E74.exists_slow E74.witBound
  obtain ⟨V, G, htop, hprof⟩ := h f hf
  have hg : E74.Good G := by
    apply E74.good_of_small
    intro t S hS
    obtain ⟨F, hF, hhit⟩ := Erdos74.hit_of_profile hprof S
    exact ⟨F, hF.trans (hsmall t S.card hS), hhit⟩
  exact Erdos74.ne_top_of_locally_colored (E74.fourColor hg) htop
