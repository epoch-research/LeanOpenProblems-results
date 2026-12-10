import FormalConjecturesUtil
import Submission.Limit
import Submission.Shell
import Submission.Branch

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

/-- Deleting the entire edge set is an admissible deletion. -/
private theorem full_admissible {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ?_, rfl⟩
  refine ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
  intro x y hxy
  exact (hxy.2 hxy.1).elim

private theorem finite_edges {G : SimpleGraph V} (A : G.Subgraph) (hA : A.verts.Finite) :
    A.edgeSet.Finite ∧ A.edgeSet.ncard ≤ A.verts.ncard.choose 2 := by
  classical
  let := hA.fintype
  rw [← A.image_coe_edgeSet_coe]
  refine ⟨(Set.toFinite _).image _, (Set.ncard_image_le (Set.toFinite _)).trans ?_⟩
  rw [← A.coe.coe_edgeFinset, Set.ncard_coe_finset, ← Set.fintypeCard_eq_ncard]
  exact A.coe.card_edgeFinset_le_card_choose_two

private theorem subgraph_dists_bdd (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n.choose 2, ?_⟩
  rintro _ ⟨A, hcard, hfin, rfl⟩
  exact (Nat.sInf_le (full_admissible A)).trans (hcard ▸ (finite_edges A hfin).2)

private theorem localize_spec {G : SimpleGraph V} {f : ℕ → ℕ}
    (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (X : Finset V) :
    ∃ D : Finset (Sym2 V), D.card ≤ f X.card ∧ ∃ b, Erdos74Tools.Good G X D b := by
  classical
  let A := (⊤ : G.Subgraph).induce (X : Set V)
  have hv : A.verts.ncard = X.card := Set.ncard_coe_finset _
  have hm : SimpleGraph.minEdgeDistToBipartite A ∈ SimpleGraph.subgraphEdgeDistsToBipartite G X.card :=
    ⟨A, hv, X.finite_toSet, rfl⟩
  have hle := (le_csSup (subgraph_dists_bdd G X.card) hm).trans (h X.card)
  obtain ⟨E, hE, hbi, hcard⟩ := Nat.sInf_mem (s := SimpleGraph.edgeDistancesToBipartite A)
    ⟨_, full_admissible A⟩
  have hfin := (finite_edges A X.finite_toSet).1.subset hE
  let c : (A.deleteEdges E).coe.Coloring Bool := hbi.toColoring (by decide)
  let b (v : V) := if hv : v ∈ X then c ⟨v,hv⟩ else false
  refine ⟨hfin.toFinset, ?_, b, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card E hfin, hcard]
    exact hle
  · intro u hu v hv hadj huve
    have he : s(u,v) ∉ E := by simpa using huve
    have ha : (A.deleteEdges E).coe.Adj ⟨u,hu⟩ ⟨v,hv⟩ := ⟨⟨hu,hv,hadj⟩,he⟩
    simpa [b, hu, hv] using c.valid ha

end Erdos74

open Erdos74Tools in
theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  classical
  intro h
  let B (k : ℕ) := branchBound k ((2 * shellRadius (k+1) + 2) * 2^(k+1+2*k))
  obtain ⟨f, hf, hslow⟩ := exists_slow_budget B
  obtain ⟨V, G, hchrom, hlocal⟩ := h f hf
  have hcol : G.Colorable 4 := by
    apply colorable_of_induces
    intro T
    apply shellFour
    intro H hHG S X hS hd
    let k := S.card - 1
    have hSk : k+1 = S.card := by dsimp [k]; omega
    obtain ⟨D,hD,b,hb⟩ := ballBipartize H X S (shellRadius S.card) k hd (by
      intro U _ hU
      obtain ⟨E,hE,c,hc⟩ := good_pullback (H := H) (G := G)
        (⟨Subtype.val, Subtype.val_injective⟩ : T ↪ V) (fun he ↦ hHG he)
        (Erdos74.localize_spec hlocal) U
      exact ⟨E, hE.trans (hslow k _ (by simpa only [B, hSk] using hU)), c, hc⟩)
    exact ⟨D, by omega, b, hb⟩
  exact chromaticNumber_ne_top_iff_exists.mpr ⟨4,hcol⟩ hchrom
