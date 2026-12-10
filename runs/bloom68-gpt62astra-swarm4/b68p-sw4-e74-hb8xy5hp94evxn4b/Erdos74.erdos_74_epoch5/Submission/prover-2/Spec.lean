import FormalConjecturesUtil
import Submission.Branch
import Submission.Shell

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
open Filter _root_.SimpleGraph Erdos74

/-- An unbounded budget can stay below prescribed values through arbitrarily large
finite initial intervals. -/
theorem exists_slow_budget (b : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ b i → f n ≤ i := by
  classical
  have he (n : ℕ) : ∃ i, n ≤ i + b i := ⟨n, by omega⟩
  let f (n : ℕ) := Nat.find (he n)
  refine ⟨f, tendsto_atTop.2 ?_, ?_⟩
  · intro m
    filter_upwards [eventually_ge_atTop ((Finset.range m).sup (fun j => j + b j) + 1)] with n hn
    by_contra! h
    have hle := Finset.le_sup (f := fun j => j + b j) (Finset.mem_range.2 h)
    have hfind : n ≤ f n + b (f n) := Nat.find_spec (he n)
    omega
  · intro i n hn
    exact Nat.find_min' (he n) (by omega : n ≤ i + b i)

variable {V : Type*} {G : SimpleGraph V}

private theorem delete_all_mem_distances (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro x y h
  exact (h.2 h.1).elim

private theorem subgraph_edge_subset_pairs (A : G.Subgraph) (hfin : A.verts.Finite) :
    A.edgeSet ⊆ ((hfin.toFinset.sym2 : Finset (Sym2 V)) : Set _) := by
  intro e he
  apply Finset.mem_sym2_iff.2
  intro a ha
  exact hfin.mem_toFinset.mpr (A.mem_verts_of_mem_edge he ha)

private theorem bdd_subgraph_distances (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  refine ⟨(n+1).choose 2, ?_⟩
  rintro _ ⟨A, hA, hfin, rfl⟩
  have hsize := Set.ncard_le_ncard (subgraph_edge_subset_pairs A hfin)
    hfin.toFinset.sym2.finite_toSet
  rw [Set.ncard_coe_finset, Finset.card_sym2, ← Set.ncard_eq_toFinset_card _ hfin, hA] at hsize
  exact (Nat.sInf_le (delete_all_mem_distances A)).trans hsize

/-- Restrict the conjectured deletion guarantee to a specified finite vertex set. -/
theorem exists_delete_bipartite_on (G : SimpleGraph V) (f : ℕ → ℕ)
    (hmax : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (S : Finset V) :
    ∃ E : Finset (Sym2 V), E.card ≤ f S.card ∧
      ((G.deleteEdges (E : Set (Sym2 V))).induce (S : Set V)).IsBipartite := by
  classical
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
  have hfin : A.verts.Finite := S.finite_toSet
  have hmem : SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite S.card :=
    ⟨A, Set.ncard_coe_finset S, hfin, rfl⟩
  have hmin := (le_csSup (bdd_subgraph_distances G S.card) hmem).trans (hmax S.card)
  obtain ⟨E, hE, hbip, hcard⟩ := Nat.sInf_mem (s := SimpleGraph.edgeDistancesToBipartite A)
    ⟨_, delete_all_mem_distances A⟩
  have hEf : E.Finite := hfin.toFinset.sym2.finite_toSet.subset
    (hE.trans (subgraph_edge_subset_pairs A hfin))
  refine ⟨hEf.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hEf, hcard]
    exact hmin
  · have heq : (G.deleteEdges (hEf.toFinset : Set (Sym2 V))).induce (S : Set V) =
        (A.deleteEdges E).coe := by
      ext x y
      rcases x with ⟨x,hx⟩
      rcases y with ⟨y,hy⟩
      change (G.deleteEdges (hEf.toFinset : Set _)).Adj x y ↔
        ((x ∈ (S : Set V) ∧ y ∈ (S : Set V) ∧ G.Adj x y) ∧ s(x,y) ∉ E)
      simp only [SimpleGraph.deleteEdges_adj, Set.Finite.coe_toFinset, hx, hy, true_and]
    rw [heq]
    exact hbip

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  classical
  intro h
  let L (i : ℕ) := 100*(i+3)^5
  obtain ⟨f, hf, hbudget⟩ := Erdos74.exists_slow_budget (fun i => Erdos74.branchBound (L i) i)
  obtain ⟨V, G, htop, hmax⟩ := h f hf
  have hhit (i : ℕ) : ∃ E : Finset (Sym2 V), E.card ≤ i ∧
      ∀ x (p : (G.deleteEdges (E : Set (Sym2 V))).Walk x x), p.length ≤ L i → Even p.length := by
    apply Erdos74.shortWalk_hitting G (L i) i
    intro S hS
    obtain ⟨E, hE, hB⟩ := Erdos74.exists_delete_bipartite_on G f hmax S
    refine ⟨E, hE.trans (hbudget i _ hS), ?_⟩
    intro x p hp _
    let q := p.induce (S : Set V) hp
    have hq := SimpleGraph.two_colorable_iff_forall_loop_even.mp hB _ q
    have hlen : q.length = p.length := by
      have hs : q.support.length = p.support.length := by
        simp only [q, SimpleGraph.Walk.support_induce, List.length_attachWith]
      rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support] at hs
      omega
    rwa [hlen] at hq
  choose E hE hp using hhit
  have hχ := (Erdos74.colorable_of_short_loop_sets G E hE hp).chromaticNumber_le
  simp [htop] at hχ
