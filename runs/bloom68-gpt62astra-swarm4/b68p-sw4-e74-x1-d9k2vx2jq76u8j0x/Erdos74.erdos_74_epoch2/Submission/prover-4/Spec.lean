import FormalConjecturesUtil
import Submission.Layer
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

/-- A finite subgraph has only finitely many possible edits, uniformly bounded in
terms of the number of its vertices, independent of the ambient graph. -/
private lemma edges_finite_bound {G : SimpleGraph V} (A : G.Subgraph) (h : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard * A.verts.ncard := by
  let pair : V × V → Sym2 V := fun (x,y) ↦ s(x,y)
  have hsub : A.edgeSet ⊆ pair '' (A.verts ×ˢ A.verts) := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      exact ⟨(x,y), ⟨A.edge_vert he, A.edge_vert he.symm⟩, rfl⟩
  have hfin := (h.prod h).image pair
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans
    ((Set.ncard_image_le (h.prod h)).trans_eq Set.ncard_prod)⟩

private lemma all_edges_edit {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨⟨fun _ ↦ 0, fun {u v} h ↦ ?_⟩⟩
  exact False.elim (h.2 h.1)

/-- The assumed bound on the maximum over subgraphs gives a set of edits on any
specified finite vertex set. Here the resulting bipartition property is expressed
using ambient walks to avoid changing vertex type later. -/
lemma local_edit_bound (G : SimpleGraph V) (f : ℕ → ℕ)
    (hmax : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (S : Finset V) :
    ∃ D : Finset (Sym2 V), D.card ≤ f S.card ∧
      ∀ (v : V) (w : (G.deleteEdges (D : Set (Sym2 V))).Walk v v),
        (∀ z ∈ w.support, z ∈ S) → Even w.length := by
  classical
  let A := (⊤ : G.Subgraph).induce (S : Set V)
  have hA : A.verts.Finite := S.finite_toSet
  have hn : A.verts.ncard = S.card := by simp [A]
  have hb : BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G S.card) := by
    refine ⟨S.card * S.card, ?_⟩
    rintro _ ⟨B, hs, hB, rfl⟩
    exact (Nat.sInf_le (all_edges_edit B)).trans (hs ▸ (edges_finite_bound B hB).2)
  have hm : SimpleGraph.minEdgeDistToBipartite A ≤ f S.card := by
    apply le_trans _ (hmax _)
    exact le_csSup hb ⟨A, hn, hA, rfl⟩
  have hit := Nat.sInf_mem (Set.nonempty_of_mem (all_edges_edit A))
  obtain ⟨E, he, hcol, hnE⟩ := hit
  have hfin := (edges_finite_bound A hA).1.subset he
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hfin, hnE]
    exact hm
  intro v w hw
  have hi : ((G.deleteEdges (↑hfin.toFinset : Set (Sym2 V))).induce (S : Set V)).Colorable 2 := by
    have hid : (G.deleteEdges (↑hfin.toFinset : Set (Sym2 V))).induce (S : Set V) =
        (A.deleteEdges E).coe := by
      ext u v
      change (G.deleteEdges (↑hfin.toFinset : Set (Sym2 V))).Adj (u : V) (v : V) ↔
        ((↑u ∈ S ∧ ↑v ∈ S ∧ G.Adj ↑u ↑v) ∧ s(↑u, ↑v) ∉ E)
      simp
    exact hid.symm ▸ hcol
  have heven := two_colorable_iff_forall_loop_even.1 hi _ (w.induce (S : Set V) hw)
  rwa [← Walk.length_map (Embedding.induce (S : Set V)).toHom, Walk.map_induce] at heven

/-- A divergent function with prescribed arbitrarily long low plateaus. -/
lemma slow_exists (cap : ℕ → ℕ) : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ i n, n ≤ cap i → f n ≤ i := by
  let g := fun k ↦ max k (cap k)
  have H (n : ℕ) : ∃ k, n ≤ g k := ⟨n, le_max_left ..⟩
  let f := fun n ↦ Nat.find (H n)
  refine ⟨f, tendsto_atTop_atTop.2 ?_, ?_⟩
  · intro b
    refine ⟨(Finset.range b).sup g + 1, fun n hn ↦ ?_⟩
    by_contra! h
    have hmem := Finset.mem_range.2 h
    have hbound := (Nat.find_spec (H n)).trans (Finset.le_sup (f := g) hmem)
    omega
  · exact fun i n h ↦ Nat.find_min' (H n) (h.trans (le_max_right ..))

-- TODO(firsching): add the remaining statements/comments

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro hall
  obtain ⟨f, hf, hslow⟩ := Erdos74.slow_exists (fun i ↦ Erdos74.hitBound (Erdos74.girthScale i) i)
  obtain ⟨V, G, hχ, hmax⟩ := hall f hf
  have hc : G.Colorable 4 := by
    apply Erdos74.layerColor
    intro i
    apply Erdos74.hitShort
    intro S hs
    obtain ⟨D, hD, hp⟩ := Erdos74.local_edit_bound G f hmax S
    exact ⟨D, hD.trans (hslow i _ hs), hp⟩
  have hfinite := hc.chromaticNumber_le
  rw [hχ] at hfinite
  exact (ENat.natCast_lt_top 4).not_ge hfinite
