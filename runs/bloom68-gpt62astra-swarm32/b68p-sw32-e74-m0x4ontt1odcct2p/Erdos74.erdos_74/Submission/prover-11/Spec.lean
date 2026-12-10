import FormalConjecturesUtil
import Submission.Annuli
import Submission.Hitting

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

namespace Erdos74.Disproof

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private lemma edge_mem_all_deletions (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
  intro x y hxy
  exact (hxy.2 hxy.1).elim

private lemma edge_subset_sym2 (A : G.Subgraph) : A.edgeSet ⊆ A.verts.sym2 := by
  intro e he
  exact Set.mem_sym2_iff_subset.mpr fun _ hx => Subgraph.mem_verts_of_mem_edge he hx

private lemma finite_sym2 {s : Set V} (hs : s.Finite) : s.sym2.Finite := by
  rw [Set.sym2_eq_mk_image]
  exact (hs.prod hs).image _

private lemma dist_bdd (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n*n, ?_⟩
  rintro _ ⟨A, hn, hf, rfl⟩
  calc SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := csInf_le' (edge_mem_all_deletions A)
    _ ≤ A.verts.sym2.ncard := Set.ncard_le_ncard (edge_subset_sym2 A) (finite_sym2 hf)
    _ ≤ (A.verts ×ˢ A.verts).ncard := by rw [Set.sym2_eq_mk_image]; exact Set.ncard_image_le (hf.prod hf)
    _ = n * n := by rw [Set.ncard_prod, hn]

/-- Turn the distance bound on subgraphs into edge exceptions for the induced graph on `S`. -/
private lemma local_delete (G : SimpleGraph V) (S : Finset V) (k : ℕ)
    (hk : SimpleGraph.maxSubgraphEdgeDistToBipartite G S.card ≤ k) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧ ((G.deleteEdges (E : Set (Sym2 V))).induce (S : Set V)).IsBipartite := by
  classical
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
  have hf : A.verts.Finite := S.finite_toSet
  have hn : A.verts.ncard = S.card := Set.ncard_coe_finset S
  have hm : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.subgraphEdgeDistsToBipartite G S.card :=
    ⟨A, hn, hf, rfl⟩
  have hle : SimpleGraph.minEdgeDistToBipartite A ≤ k := (le_csSup (dist_bdd G _) hm).trans hk
  obtain ⟨E, hEA, hbi, he⟩ := Nat.sInf_mem (show (SimpleGraph.edgeDistancesToBipartite A).Nonempty from
    ⟨_, edge_mem_all_deletions A⟩)
  have hEf : E.Finite := (finite_sym2 hf).subset (hEA.trans (edge_subset_sym2 A))
  refine ⟨hEf.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hEf, he]
    exact hle
  · rw [Set.Finite.coe_toFinset]
    obtain ⟨c⟩ := hbi
    refine ⟨Coloring.mk (fun v => c v) ?_⟩
    intro x y hxy
    have h := SimpleGraph.deleteEdges_adj.mp (SimpleGraph.induce_adj.mp hxy)
    exact c.valid ⟨⟨x.prop, y.prop, h.1⟩, h.2⟩

/-- Any family of finite thresholds is respected by some divergent function. -/
private theorem exists_slow_schedule (B : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ B i → f n ≤ i := by
  classical
  have h : ∀ n : ℕ, ∃ i, n ≤ max i (B i) := fun n => ⟨n, le_max_left _ _⟩
  let f : ℕ → ℕ := fun n => Nat.find (h n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro k
    let M := (Finset.range k).sup (fun i => max i (B i))
    refine ⟨M + 1, fun n hn => ?_⟩
    by_contra! hlt
    have hle : max (f n) (B (f n)) ≤ M :=
      Finset.le_sup (f := fun i => max i (B i)) (Finset.mem_range.mpr hlt)
    have hspec : n ≤ max (f n) (B (f n)) := Nat.find_spec (h n)
    omega
  · intro i n hn
    exact Nat.find_min' (h n) (hn.trans (le_max_right i (B i)))

end Erdos74.Disproof

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  classical
  intro h
  let B (i : ℕ) := E74Work.treeBudget (E74Work.scale i) i
  obtain ⟨f, hf, hB⟩ := Disproof.exists_slow_schedule B
  obtain ⟨V, G, htop, hG⟩ := h f hf
  have hc : G.Colorable 4 := by
    apply E74Work.four_of_cuts
    intro i
    apply E74Work.small_cut_of_local
    intro S hS
    exact Disproof.local_delete G S i ((hG _).trans (hB i _ hS))
  have := hc.chromaticNumber_le
  rw [htop] at this
  simpa using this
