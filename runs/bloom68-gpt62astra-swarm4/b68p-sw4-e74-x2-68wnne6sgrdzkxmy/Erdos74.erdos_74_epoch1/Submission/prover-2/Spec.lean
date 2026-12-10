import FormalConjecturesUtil
import Submission.Color
import Submission.Hit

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

namespace E74Bridge

open Erdos74

universe u
variable {V : Type u} {G : SimpleGraph V}

private theorem allEdgesMem (A : G.Subgraph) :
    A.edgeSet.ncard ∈ Erdos74.SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) ?_⟩, rfl⟩
  intro x y hxy
  exact (hxy.2 hxy.1).elim

private theorem edgeSubset (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet ⊆ (hA.toFinset.sym2 : Set (Sym2 V)) := by
  intro e he
  exact Finset.mem_sym2_iff.mpr fun _ hv ↦ hA.mem_toFinset.mpr (Subgraph.mem_verts_of_mem_edge he hv)

private theorem distBdd (G : SimpleGraph V) (n : ℕ) :
    BddAbove (Erdos74.SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨(n+1).choose 2, ?_⟩
  rintro _ ⟨A, hn, hA, rfl⟩
  apply le_trans (csInf_le (OrderBot.bddBelow _) (allEdgesMem A))
  have h := Set.ncard_le_ncard (edgeSubset A hA) (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, Finset.card_sym2, ← Set.ncard_eq_toFinset_card _ hA, hn] at h

/-- On a finite set of vertices, an upper bound on the maximum bipartization number
produces an actual edge-deletion set and a two-coloring outside those edges. -/
private theorem localColor (f : ℕ → ℕ) (hg : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n)
    (S : Finset V) :
    ∃ D : Finset (Sym2 V), D.card ≤ f S.card ∧ ∃ c : V → Fin 2,
      ∀ {x y : V}, x ∈ S → y ∈ S → (G.deleteEdges (D : Set (Sym2 V))).Adj x y → c x ≠ c y := by
  classical
  let A := (⊤ : G.Subgraph).induce (S : Set V)
  have hAfin : A.verts.Finite := S.finite_toSet
  have hAcard : A.verts.ncard = S.card := Set.ncard_coe_finset S
  have hmax : Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ f S.card :=
    (le_csSup (distBdd G S.card) ⟨A, hAcard, hAfin, rfl⟩).trans (hg S.card)
  obtain ⟨E, hEA, ⟨c⟩, hcard⟩ := Nat.sInf_mem ⟨_, allEdgesMem A⟩
  have hE : E.Finite := (Finset.finite_toSet _).subset (hEA.trans (edgeSubset A hAfin))
  refine ⟨hE.toFinset, ?_, fun x ↦ if hx : x ∈ S then c ⟨x, hx⟩ else 0, ?_⟩
  · rwa [← Set.ncard_eq_toFinset_card _ hE, hcard]
  · intro x y hx hy hxy
    simp only [dif_pos hx, dif_pos hy]
    apply c.valid
    have he := SimpleGraph.deleteEdges_adj.mp hxy
    exact ⟨⟨hx,hy,he.1⟩, fun h ↦ he.2 (hE.mem_toFinset.mpr h)⟩


/-- A divergent function that stays below `i+1` throughout each prescribed interval
`[0,B i]`. No monotonicity assumptions on the interval endpoints are needed. -/
private theorem existsSlow (B : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ B i → f n ≤ i+1 := by
  classical
  have ex (n : ℕ) : ∃ i : ℕ, n ≤ B i + i := ⟨n, by omega⟩
  let f := fun n ↦ Nat.find (ex n)
  refine ⟨f, Filter.tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro t
    refine ⟨(Finset.range t).sup (fun i ↦ B i + i) + 1, ?_⟩
    intro n hn
    by_contra! hfn
    have hm := Finset.le_sup (f := fun i ↦ B i + i) (Finset.mem_range.mpr hfn)
    have hnf : n ≤ B (f n) + f n := Nat.find_spec (ex n)
    omega
  · intro i n hn
    exact (Nat.find_min' (ex n) (show n ≤ B i + i by omega)).trans (Nat.le_succ i)

end E74Bridge

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro h
  obtain ⟨f, hf, hslow⟩ := E74Bridge.existsSlow (fun i ↦ E74Hit.bound (1000*(i+2)^5) (i+1))
  obtain ⟨V, G, hG, hloc⟩ := h f hf
  apply (E74Color.colorable_of_hits G ?_) hG
  intro i
  apply E74Hit.hits_of_local
  intro S hS
  obtain ⟨D, hD, c, hc⟩ := E74Bridge.localColor f hloc S
  exact ⟨D, hD.trans (hslow i S.card hS), c, hc⟩
