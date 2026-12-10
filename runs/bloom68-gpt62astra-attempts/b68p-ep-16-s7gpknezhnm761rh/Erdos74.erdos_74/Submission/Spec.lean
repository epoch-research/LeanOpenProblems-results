import FormalConjecturesUtil
import Submission.FourColorRepair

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

/- A divergent bound forcing four-colorability

For each positive `t`, use a budget strictly below `t` up to the vertex count
`2 * Repair.bound t`. This rules out every obstruction from the repair theorem:
a set of at most `Repair.bound t` edges involves at most `2 * Repair.bound t` vertices.
-/

namespace Erdos74.Counterexample

open Erdos74 Erdos74.Repair

universe u
variable {V : Type u}

private theorem allDist {G : SimpleGraph V} (A : G.Subgraph) :
    A.edgeSet.ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
  refine ⟨A.edgeSet, (fun _ h ↦ h), ?_, rfl⟩
  refine ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
  intro x y h
  exact False.elim (h.2 h.1)

private theorem maxBdd (G : SimpleGraph V) (n : ℕ) :
    BddAbove (G.subgraphEdgeDistsToBipartite n) := by
  classical
  refine ⟨n.choose 2, ?_⟩
  rintro _ ⟨A, hA, hF, rfl⟩
  let _ := hF.fintype
  refine (csInf_le' (allDist A)).trans ?_
  calc A.edgeSet.ncard = (Sym2.map ((↑) : A.verts → V) '' A.coe.edgeSet).ncard := by rw [A.image_coe_edgeSet_coe]
       _ ≤ A.coe.edgeSet.ncard := Set.ncard_image_le
       _ = A.coe.edgeFinset.card := by rw [A.coe.edgeFinset_card, Set.fintypeCard_eq_ncard]
       _ ≤ (Fintype.card A.verts).choose 2 := A.coe.card_edgeFinset_le_card_choose_two
       _ = n.choose 2 := by rw [Set.fintypeCard_eq_ncard, hA]

/-- Obtain an actual finite deletion set in the ambient edge type. -/
private theorem extract {G : SimpleGraph V} {f : ℕ → ℕ} (h : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n)
    (A : G.Subgraph) (hF : A.verts.Finite) :
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧ E.ncard ≤ f A.verts.ncard ∧
      (A.deleteEdges E).coe.IsBipartite := by
  classical
  have hm := (le_csSup (maxBdd G A.verts.ncard) (show SimpleGraph.minEdgeDistToBipartite A ∈ G.subgraphEdgeDistsToBipartite A.verts.ncard from ⟨A, rfl, hF, rfl⟩)).trans (h _)
  obtain ⟨E, hE, hB, heq⟩ := Nat.sInf_mem (⟨_, allDist A⟩ : (SimpleGraph.edgeDistancesToBipartite A).Nonempty)
  let _ := hF.fintype
  have hEfin : A.edgeSet.Finite := by rw [← A.image_coe_edgeSet_coe]; exact (Set.toFinite _).image _
  exact ⟨E, hE, hEfin.subset hE, heq ▸ hm, hB⟩

/-- Finite-to-infinite conclusion with the ordinary mathlib ENat chromatic number. -/
private theorem notTop_of_locally_four (G : SimpleGraph V)
    (h : ∀ s : Finset V, (G.induce (s : Set V)).Colorable 4) : G.chromaticNumber ≠ ⊤ := by
  classical
  obtain ⟨c, hc⟩ := Finset.rado_selection_subtype (β := fun _ : V ↦ Fin 4) (fun s x ↦ (h s).some x)
  apply chromaticNumber_ne_top_iff_exists.mpr
  refine ⟨4, ⟨Coloring.mk c ?_⟩⟩
  intro x y hxy
  let s : Finset V := {x, y}
  have hx : x ∈ s := by simp [s]
  have hy : y ∈ s := by simp [s]
  obtain ⟨t, hst, hct⟩ := hc s
  rw [hct ⟨x, hx⟩, hct ⟨y, hy⟩]
  exact (h t).some.valid hxy

/-- No monotonicity or unboundedness of the input witness-size bound is needed. -/
private theorem cutoffExists (B : ℕ → ℕ) (n : ℕ) : ∃ k, n ≤ B (k+1) + k :=
  ⟨n, Nat.le_add_left n _⟩

private def slow (B : ℕ → ℕ) (n : ℕ) : ℕ := Nat.find (cutoffExists B n)

private theorem slow_le {B : ℕ → ℕ} {n k : ℕ} (h : n ≤ B (k+1)) : slow B n ≤ k :=
  Nat.find_min' _ (h.trans (Nat.le_add_right _ _))

private theorem slow_tendsto (B : ℕ → ℕ) : Tendsto (slow B) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun k ↦ ?_
  let g := fun i ↦ B (i+1) + i
  refine ⟨(Finset.range k).sup g + 1, fun n hn ↦ ?_⟩
  rw [slow, Nat.le_find_iff]
  intro i hi hni
  have hle : g i ≤ (Finset.range k).sup g := Finset.le_sup (Finset.mem_range.mpr hi)
  exact (Nat.not_succ_le_self _ (hn.trans (hni.trans hle)))

private def sym (e : V × V) : Sym2 V := s(e.1,e.2)
private noncomputable def orient (z : Sym2 V) : V × V := z.out

private theorem sym_orient (z : Sym2 V) : sym (orient z) = z := by
  rw [orient,sym,Sym2.mk,z.out_eq]

private theorem eq_or_swap {a b : V × V} (h : sym a = sym b) : a = b ∨ a = b.swap := by
  obtain ⟨a,b1⟩ := a; obtain ⟨c,d⟩ := b
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

/-- The bound counts edges, while the budget is indexed by vertices. -/
private def budget := slow (fun t ↦ 2 * Repair.bound t)

private theorem budget_small (t n : ℕ) (ht : 0 < t) (hn : n ≤ 2*Repair.bound t) : budget n < t := by
  cases t with
  | zero => omega
  | succ k => exact Nat.lt_succ_of_le (slow_le (B:=fun t ↦ 2*Repair.bound t) hn)

/-- Apply the deletion bound to the induced graph on the endpoints of a set `F`.
By using one orientation per edge we count each deleted edge at most once. -/
private theorem law_ambient [DecidableEq V] {G : SimpleGraph V}
    (hG : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ budget n) (E : Edges V)
    (hedge : ∀ e∈E, G.Adj e.1 e.2) (hori : ∀ e∈E, orient (sym e) = e) : Law E := by
  classical
  intro t ht F hFE hsize
  let W := ends F
  let A := (⊤ : G.Subgraph).induce (W : Set V)
  obtain ⟨D,_,hDf,hsizeD,hcolor⟩ := extract hG A W.finite_toSet
  let p := hcolor.some
  let c (x : V) : Bool := if h : x ∈ W then finTwoEquiv (p ⟨x,h⟩) else false
  have converts (e : V × V) (he : e ∈ bad c F) : sym e ∈ D := by
    obtain ⟨heF,hbad⟩ := Finset.mem_filter.mp he
    obtain ⟨hx,hy⟩ := ends_mem heF
    by_contra hgood
    have hAdj : (A.deleteEdges D).coe.Adj ⟨e.1,hx⟩ ⟨e.2,hy⟩ :=
      ⟨⟨hx, hy, hedge e (hFE heF)⟩, hgood⟩
    apply p.valid hAdj
    apply finTwoEquiv.injective
    simpa [c, W, hx, hy] using hbad
  have hcard : (bad c F).card ≤ hDf.toFinset.card := by
    apply Finset.card_le_card_of_injOn sym
    · intro e he; simpa using converts e he
    · intro a ha b hb hab
      exact (hori a (hFE (Finset.mem_filter.mp ha).1)).symm.trans ((congrArg orient hab).trans (hori b (hFE (Finset.mem_filter.mp hb).1)))
  have hDW : hDf.toFinset.card ≤ budget W.card := by rw [← Set.ncard_eq_toFinset_card _ hDf]; simpa [A] using hsizeD
  have hW : W.card ≤ 2*Repair.bound t := (card_ends _).trans (Nat.mul_le_mul_left 2 hsize)
  exact ⟨c, (hcard.trans hDW).trans_lt (budget_small t W.card ht hW)⟩

private theorem four_finite {G : SimpleGraph V} (hG : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ budget n)
    (s : Finset V) : (G.induce (s : Set V)).Colorable 4 := by
  classical
  let P := (s ×ˢ s).filter (fun e : V × V ↦ G.Adj e.1 e.2)
  let E := (P.image sym).image orient
  have hori : ∀ e∈E, orient (sym e) = e := by
    intro e he; obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp he; rw [sym_orient]
  have hadj : ∀ e∈E, G.Adj e.1 e.2 := by
    intro e he; obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    have h := (Finset.mem_filter.mp hp).2
    rcases eq_or_swap (sym_orient (sym p)) with h1 | h2
    · rw [h1]; exact h
    · rw [h2]; exact h.symm
  obtain ⟨p,hp⟩ := four_of_law E (law_ambient hG E hadj hori)
  let enc : (Bool × Bool) ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  refine ⟨Coloring.mk (fun x ↦ enc (p x.val)) ?_⟩
  intro x y hxy heq
  have huv := enc.injective heq
  let a : V × V := (x.val,y.val)
  have ha : a ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨x.property,y.property⟩, hxy⟩
  have hneq := hp (orient (sym a)) (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha))
  rcases eq_or_swap (sym_orient (sym a)) with h | h
  · rw [h] at hneq; exact hneq huv
  · rw [h] at hneq; exact hneq huv.symm

end Erdos74.Counterexample

open Erdos74.Counterexample in
theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  intro claimed
  obtain ⟨V, G, htop, hG⟩ := claimed budget (slow_tendsto _)
  exact notTop_of_locally_four G (four_finite hG) htop
