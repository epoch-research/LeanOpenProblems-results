import FormalConjecturesUtil
import Submission.E74Core
import Submission.E74Shell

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


private theorem allEdges_mem {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, Set.Subset.rfl, ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩, rfl⟩
  intro x y hxy
  exact (hxy.2 (Subgraph.mem_edgeSet.mpr hxy.1)).elim

private theorem edges_within_pairs {G : SimpleGraph V} (A : G.Subgraph) (ha : A.verts.Finite) :
    A.edgeSet ⊆ (ha.toFinset.sym2 : Finset (Sym2 V)) := by
  intro e he
  exact Finset.mem_sym2_iff.mpr (fun _ h => ha.mem_toFinset.mpr (Subgraph.mem_verts_of_mem_edge he h))

private theorem dist_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨(n+1).choose 2, ?_⟩
  rintro _ ⟨A, hn, hfin, rfl⟩
  calc
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := Nat.sInf_le (allEdges_mem A)
    _ ≤ ((hfin.toFinset.sym2 : Finset (Sym2 V)) : Set (Sym2 V)).ncard :=
      Set.ncard_le_ncard (edges_within_pairs A hfin)
    _ = (n+1).choose 2 := by rw [Set.ncard_coe_finset, Finset.card_sym2, ← hn, Set.ncard_eq_toFinset_card _ hfin]

/-- The maximal distance bound yields a 2-coloring on every finite vertex set, with a
finite set of exceptions controlling all monochromatic adjacencies. -/
private theorem get_defects {G : SimpleGraph V} {f : ℕ → ℕ}
    (hG : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) (S : Finset V) :
    E74.Good G (S : Set V) (f S.card) := by
  classical
  let A := (⊤ : G.Subgraph).induce (↑S : Set V)
  have hfin : A.verts.Finite := S.finite_toSet
  have hA : SimpleGraph.minEdgeDistToBipartite A ∈
      SimpleGraph.subgraphEdgeDistsToBipartite G S.card := ⟨A, by simp [A], hfin, rfl⟩
  have hle := (le_csSup (dist_bddAbove G S.card) hA).trans (hG S.card)
  obtain ⟨E, hEsub, ⟨c⟩, heq⟩ := Nat.sInf_mem (Set.nonempty_of_mem (allEdges_mem A))
  have hEfin : E.Finite := S.sym2.finite_toSet.subset <|
    hEsub.trans (by simpa [A] using edges_within_pairs A hfin)
  let c' : V → Fin 2 := fun x => if hx : x ∈ S then c ⟨x,hx⟩ else 0
  refine ⟨c', hEfin.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hEfin, heq]
    exact hle
  · intro x y hx hy hxy heq'
    change x ∈ S at hx
    change y ∈ S at hy
    apply hEfin.mem_toFinset.mpr
    by_contra hh
    have gxy : (A.deleteEdges E).coe.Adj ⟨x,hx⟩ ⟨y,hy⟩ := ⟨⟨hx, hy, hxy⟩, hh⟩
    exact c.valid gxy (by simpa [c', hx, hy] using heq')

/-- A budget tending to infinity sufficiently slowly for a prescribed list of test sizes. -/
private noncomputable def slowBudget (w : ℕ → ℕ) (n : ℕ) := sInf {m : ℕ | n ≤ w m + m}

private theorem slowBudget_le (w : ℕ → ℕ) {m n : ℕ} (h : n ≤ w m) : slowBudget w n ≤ m :=
  Nat.sInf_le (show n ≤ w m + m by omega)

private theorem slowBudget_tendsto (w : ℕ → ℕ) : Tendsto (slowBudget w) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let L := (Finset.range b).sup (fun i => w i + i)
  filter_upwards [eventually_ge_atTop (L+1)] with n hn
  have hmem : n ≤ w (slowBudget w n) + slowBudget w n :=
    Nat.sInf_mem (s := {i | n ≤ w i + i}) ⟨n, by simp⟩
  by_contra! h
  have hh : w (slowBudget w n) + slowBudget w n ≤ L :=
    Finset.le_sup (f := fun i => w i + i) (Finset.mem_range.mpr h)
  omega

private theorem finite_color_compactness {G : SimpleGraph V}
    (h : ∀ W : Finset V, ∃ c : V → Bool × Fin 2,
      ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → G.Adj x y → c x ≠ c y) : G.chromaticNumber ≠ ⊤ := by
  classical
  choose g hg using h
  obtain ⟨c,hc⟩ := Finset.rado_selection (β := fun _ => Bool × Fin 2) g
  let col : G.Coloring (Bool × Fin 2) := Coloring.mk c (by
    intro x y hxy
    obtain ⟨t, ht, hc'⟩ := hc {x,y}
    have hx : x ∈ ({x,y} : Finset V) := by simp
    have hy : y ∈ ({x,y} : Finset V) := by simp
    rw [hc' x hx, hc' y hy]
    exact hg t (ht hx) (ht hy) hxy)
  exact chromaticNumber_ne_top_iff_exists.mpr ⟨_, col.colorable⟩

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

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  classical
  intro h
  let w := fun m => E74.wbound (E74.shellRad (m+1)) (2*(m+1)) m
  obtain ⟨V, G, hinf, hG⟩ := h (Erdos74.slowBudget w) (Erdos74.slowBudget_tendsto w)
  have hnear (m : ℕ) (B : Finset V) (hB : B.card ≤ 2*(m+1)) :
      E74.Good G (E74.Near G (E74.shellRad (m+1)) B) m := by
    apply E74.good_near G _ (2*(m+1)) m B hB
    intro W hW
    obtain ⟨c, D, hD, hc⟩ := Erdos74.get_defects hG W
    exact ⟨c, D, hD.trans (Erdos74.slowBudget_le w hW), hc⟩
  apply Erdos74.finite_color_compactness _ hinf
  intro W
  exact E74.four_of_good G hnear (Erdos74.get_defects hG W)

