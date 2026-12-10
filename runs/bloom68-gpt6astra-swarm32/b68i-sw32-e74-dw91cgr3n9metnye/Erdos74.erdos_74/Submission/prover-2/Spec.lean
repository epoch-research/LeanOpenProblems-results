import FormalConjecturesUtil
import Submission.SparsePotential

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

/-
The helper bodies below are reproduced from prover32's `FinalHook` and
parent23child's `FinalAssembly`. They are placed after the original declarations
so the original definitions remain literal in this file. Their imports of
`Spec`/`FinalHook` are omitted to avoid a circular import; the other dependencies
are provided by `Submission.SparsePotential` above.
-/

/- Final transport to the exact Erdős 74 definitions. Compiled Lean 4.33.1.
When importing this into Spec, replace this import by a separate unchanged
Definitions module, OR paste everything below this import after the Spec defs.
No theorem below references either original admitted theorem. -/

open Filter SimpleGraph

namespace Erdos74.Hook32

open Erdos74

universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

lemma delete_all_bipartite (A : G.Subgraph) :
    IsBipartite (A.deleteEdges A.edgeSet).coe := by
  refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
  intro v w h
  exact (h.2 h.1).elim

lemma edgeDistances_nonempty (A : G.Subgraph) :
    (SimpleGraph.edgeDistancesToBipartite A).Nonempty :=
  ⟨_, A.edgeSet, Set.Subset.rfl, delete_all_bipartite A, rfl⟩

lemma minEdgeDist_attained (A : G.Subgraph) :
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ (A.deleteEdges E).coe.IsBipartite ∧
      E.ncard = SimpleGraph.minEdgeDistToBipartite A := by
  obtain ⟨E, hE, hb, heq⟩ := Nat.sInf_mem (edgeDistances_nonempty A)
  exact ⟨E, hE, hb, heq⟩

lemma minEdgeDist_le_edge_ncard (A : G.Subgraph) :
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := by
  apply Nat.sInf_le
  exact ⟨A.edgeSet, Set.Subset.rfl, delete_all_bipartite A, rfl⟩

lemma edge_ncard_le_verts_square (A : G.Subgraph) (hfin : A.verts.Finite) :
    A.edgeSet.ncard ≤ A.verts.ncard ^ 2 := by
  have hs : A.edgeSet ⊆ (fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts) := by
    intro e he
    obtain ⟨v, w⟩ := e
    exact ⟨(v, w), ⟨A.edge_vert he, A.edge_vert (A.adj_symm he)⟩, rfl⟩
  calc
    A.edgeSet.ncard ≤ ((fun p : V × V => s(p.1, p.2)) '' (A.verts ×ˢ A.verts)).ncard :=
      Set.ncard_le_ncard hs ((hfin.prod hfin).image _)
    _ ≤ (A.verts ×ˢ A.verts).ncard := Set.ncard_image_le (hfin.prod hfin)
    _ = A.verts.ncard ^ 2 := by rw [Set.ncard_prod, pow_two]

lemma subgraph_dists_bddAbove (G : SimpleGraph V) (n : ℕ) :
    BddAbove (SimpleGraph.subgraphEdgeDistsToBipartite G n) := by
  refine ⟨n ^ 2, ?_⟩
  rintro k ⟨A, hn, hfin, rfl⟩
  calc
    SimpleGraph.minEdgeDistToBipartite A ≤ A.edgeSet.ncard := minEdgeDist_le_edge_ncard A
    _ ≤ A.verts.ncard ^ 2 := edge_ncard_le_verts_square A hfin
    _ = n ^ 2 := by rw [hn]

lemma minEdgeDist_le_max (A : G.Subgraph) (hfin : A.verts.Finite) :
    SimpleGraph.minEdgeDistToBipartite A ≤
    SimpleGraph.maxSubgraphEdgeDistToBipartite G A.verts.ncard := by
  apply le_csSup (subgraph_dists_bddAbove G A.verts.ncard)
  exact ⟨A, rfl, hfin, rfl⟩

lemma finite_edges (A : G.Subgraph) (hfin : A.verts.Finite) : A.edgeSet.Finite := by
  apply ((hfin.prod hfin).image (fun p : V × V => s(p.1, p.2))).subset
  intro e he
  obtain ⟨v, w⟩ := e
  exact ⟨(v, w), ⟨A.edge_vert he, A.edge_vert (A.adj_symm he)⟩, rfl⟩

open Classical in
/-- The formulation consumed by the short-parity-signature kernel. -/
def EdgeBound (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ X : Finset (Sym2 V), (↑X : Set (Sym2 V)) ⊆ G.edgeSet →
    ∃ S : Finset (Sym2 V), S ⊆ X ∧ S.card ≤ f (2 * X.card) ∧
      (fromEdgeSet (↑(X \ S) : Set (Sym2 V))).IsBipartite

lemma endpoint_card_le (X : Finset (Sym2 V)) [DecidableEq V] :
    (X.biUnion Sym2.toFinset).card ≤ 2 * X.card := by
  calc
    _ ≤ ∑ e ∈ X, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ X, 2 := Finset.sum_le_sum fun e _ => by
      rw [Sym2.card_toFinset]
      split_ifs <;> omega
    _ = _ := by simp [Nat.mul_comm]

lemma edgeBound_of_profile (G : SimpleGraph V) {f : ℕ → ℕ} (hf : Monotone f)
    (hG : ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) : EdgeBound G f := by
  classical
  intro X hX
  let U : Finset V := X.biUnion Sym2.toFinset
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (U : Set V)
  have hAfin : A.verts.Finite := U.finite_toSet
  obtain ⟨E, hEA, ⟨c⟩, hEcard⟩ := minEdgeDist_attained A
  have hEfin : E.Finite := (finite_edges A hAfin).subset hEA
  let S := X.filter (· ∈ E)
  have hS : S ⊆ X := Finset.filter_subset _ _
  have hScard : S.card ≤ E.ncard := by
    rw [Set.ncard_eq_toFinset_card E hEfin]
    apply Finset.card_le_card
    intro e he
    exact hEfin.mem_toFinset.mpr (Finset.mem_filter.mp he).2
  have hAcard : A.verts.ncard ≤ 2 * X.card := by
    change (U : Set V).ncard ≤ 2 * X.card
    rw [Set.ncard_coe_finset]
    exact endpoint_card_le X
  refine ⟨S, hS, hScard.trans (hEcard ▸
    (minEdgeDist_le_max A hAfin).trans ((hG _).trans (hf hAcard))), ?_⟩
  let c' : V → Fin 2 := fun v => if hv : v ∈ A.verts then c ⟨v, hv⟩ else 0
  refine ⟨Coloring.mk c' ?_⟩
  intro v w hvw
  have he : s(v,w) ∈ X \ S := ((fromEdgeSet_adj _).mp hvw).1
  have hv : v ∈ A.verts := by
    exact Finset.mem_biUnion.mpr ⟨s(v,w), (Finset.mem_sdiff.mp he).1,
      Sym2.mem_toFinset.mpr (Sym2.mem_mk_left v w)⟩
  have hw : w ∈ A.verts := by
    exact Finset.mem_biUnion.mpr ⟨s(v,w), (Finset.mem_sdiff.mp he).1,
      Sym2.mem_toFinset.mpr (Sym2.mem_mk_right v w)⟩
  have hnot : s(v,w) ∉ E := by
    intro h
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, h⟩)
  have hadj : (A.deleteEdges E).coe.Adj ⟨v,hv⟩ ⟨w,hw⟩ :=
    ⟨⟨hv, hw, hX (Finset.mem_sdiff.mp he).1⟩, hnot⟩
  simpa only [c', dif_pos hv, dif_pos hw] using c.valid hadj

lemma EdgeBound.of_injective_hom {f : ℕ → ℕ} (hG : EdgeBound G f)
    (φ : H →g G) (hφ : Function.Injective φ) : EdgeBound H f := by
  classical
  intro X hX
  let ψ := Sym2.map φ
  have hψ : Function.Injective ψ := Sym2.map.injective hφ
  let Y := X.image ψ
  have hY : (↑Y : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    obtain ⟨e, heX, rfl⟩ := Finset.mem_image.mp he
    induction e using Sym2.ind with
    | h v w => exact φ.map_adj (hX heX)
  obtain ⟨T, hTY, hTcard, ⟨c⟩⟩ := hG Y hY
  let S := X.filter (fun e => ψ e ∈ T)
  have hS : S ⊆ X := Finset.filter_subset _ _
  have hScard : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn ψ
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · exact hψ.injOn
  have hYcard : Y.card = X.card := Finset.card_image_of_injective _ hψ
  refine ⟨S, hS, hScard.trans (by simpa only [hYcard] using hTcard), ?_⟩
  refine ⟨Coloring.mk (fun v => c (φ v)) ?_⟩
  intro v w hvw
  apply c.valid
  obtain ⟨he, hne⟩ := (fromEdgeSet_adj _).mp hvw
  apply (fromEdgeSet_adj _).mpr
  refine ⟨?_, fun h => hne (hφ h)⟩
  apply Finset.mem_sdiff.mpr
  constructor
  · exact Finset.mem_image.mpr ⟨s(v,w), (Finset.mem_sdiff.mp he).1, rfl⟩
  · intro h
    exact (Finset.mem_sdiff.mp he).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, h⟩)

/-- Edge-local deletion bounds apply to every actual finite subgraph. -/
lemma EdgeBound.subgraph_deletion {f : ℕ → ℕ} (hG : EdgeBound G f)
    (A : G.Subgraph) (hA : A.verts.Finite) :
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
      (A.deleteEdges E).coe.IsBipartite ∧ E.ncard ≤ f (2 * A.edgeSet.ncard) := by
  classical
  have hAfin := finite_edges A hA
  let X := hAfin.toFinset
  have hX : (↑X : Set (Sym2 V)) ⊆ G.edgeSet := by
    simpa only [X, Set.Finite.coe_toFinset] using A.edgeSet_subset
  obtain ⟨S, hSX, hScard, ⟨c⟩⟩ := hG X hX
  refine ⟨S, ?_, ⟨Coloring.mk (fun v => c v.val) ?_⟩, ?_⟩
  · intro e he
    exact hAfin.mem_toFinset.mp (hSX he)
  · intro v w hvw
    apply c.valid
    apply (fromEdgeSet_adj _).mpr
    refine ⟨Finset.mem_sdiff.mpr ⟨hAfin.mem_toFinset.mpr hvw.1, hvw.2⟩, ?_⟩
    exact G.ne_of_adj (A.adj_sub hvw.1)
  · simpa only [Set.ncard_coe_finset, X, ← Set.ncard_eq_toFinset_card A.edgeSet hAfin]
      using hScard

lemma colorable_of_finite_edgeBound (f : ℕ → ℕ)
    (hfinite : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      EdgeBound H f → H.Colorable 4)
    (G : SimpleGraph V) (hG : EdgeBound G f) : G.Colorable 4 := by
  classical
  apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
  intro A hA
  letI : Fintype A.verts := hA.fintype
  let φ : A.coe →g G := ⟨Subtype.val, fun h => A.adj_sub h⟩
  exact (hfinite A.verts A.coe (hG.of_injective_hom φ Subtype.val_injective)).some

/-- A slowly growing inverse, adapted from prover15's numerical hook. -/
def slowInverse (F : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.find (show ∃ k : ℕ, n ≤ F (k + 1) + k + 1 from ⟨n, by omega⟩)

lemma slowInverse_spec (F : ℕ → ℕ) (n : ℕ) :
    n ≤ F (slowInverse F n + 1) + slowInverse F n + 1 := by
  unfold slowInverse
  exact Nat.find_spec (p := fun k : ℕ ↦ n ≤ F (k + 1) + k + 1) ⟨n, by omega⟩

lemma slowInverse_lt (F : ℕ → ℕ) {n d : ℕ} (hd : 0 < d) (hn : n ≤ F d) :
    slowInverse F n < d := by
  have hsub : d - 1 + 1 = d := by omega
  have hbound : n ≤ F ((d - 1) + 1) + (d - 1) + 1 := by
    rw [hsub]
    omega
  have hfind : slowInverse F n ≤ d - 1 := Nat.find_le hbound
  omega

lemma slowInverse_monotone (F : ℕ → ℕ) : Monotone (slowInverse F) := by
  intro a b hab
  exact Nat.find_le (hab.trans (slowInverse_spec F b))

lemma slowInverse_tendsto (F : ℕ → ℕ) : Tendsto (slowInverse F) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  let B := (Finset.range b).sup fun k ↦ F (k + 1) + k + 1
  refine ⟨B + 1, fun n hn ↦ ?_⟩
  by_contra h
  have hlt : slowInverse F n < b := by omega
  have hmem : slowInverse F n ∈ Finset.range b := Finset.mem_range.mpr hlt
  have hle : F (slowInverse F n + 1) + slowInverse F n + 1 ≤ B :=
    Finset.le_sup (f := fun k ↦ F (k + 1) + k + 1) hmem
  have hs := slowInverse_spec F n
  omega

/-- The exact original conjecture is false once the finite multiscale theorem is supplied. -/
theorem disproof_of_finite_colorability (F : ℕ → ℕ)
    (hfinite : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      EdgeBound H (slowInverse F) → H.Colorable 4) :
    ¬ (∀ f : ℕ → ℕ, Tendsto f atTop atTop →
      ∃ (V : Type u) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
        ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) := by
  intro h
  obtain ⟨V, G, hchrom, hbound⟩ := h (slowInverse F) (slowInverse_tendsto F)
  have hc : G.Colorable 4 := colorable_of_finite_edgeBound (slowInverse F) hfinite G
    (edgeBound_of_profile G (slowInverse_monotone F) hbound)
  have hle := hc.chromaticNumber_le
  rw [hchrom] at hle
  exact (ENat.top_ne_natCast 4) (le_antisymm hle le_top)

/-- A bounded-size actual obstruction in every finite non-four-colorable graph
settles the exact conjecture negatively. No infinite-to-finite transport is
required from the supplied witness theorem. -/
theorem disproof_of_finite_witness (F : ℕ → ℕ)
    (hkernel : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      ¬ H.Colorable 4 →
      ∃ (A : H.Subgraph) (d : ℕ), 0 < d ∧ A.verts.Finite ∧ A.verts.ncard ≤ F d ∧
        ∀ E : Set (Sym2 W), E ⊆ A.edgeSet → (A.deleteEdges E).coe.IsBipartite →
          d ≤ E.ncard) :
    ¬ (∀ f : ℕ → ℕ, Tendsto f atTop atTop →
      ∃ (V : Type u) (G : SimpleGraph V), G.chromaticNumber = ⊤ ∧
        ∀ n, G.maxSubgraphEdgeDistToBipartite n ≤ f n) := by
  apply disproof_of_finite_colorability (fun d => 2 * (F d) ^ 2)
  intro W _ H hH
  by_contra hn
  obtain ⟨A, d, hd, hAfin, hAsize, hAdefect⟩ := hkernel W H hn
  obtain ⟨E, hEA, hEbip, hEcard⟩ := hH.subgraph_deletion A hAfin
  have hcount : 2 * A.edgeSet.ncard ≤ 2 * (F d) ^ 2 := by
    apply Nat.mul_le_mul_left
    exact (edge_ncard_le_verts_square A hAfin).trans (Nat.pow_le_pow_left hAsize 2)
  have hlt := slowInverse_lt (fun d => 2 * (F d) ^ 2) hd hcount
  exact (not_le_of_gt hlt) ((hAdefect E hEA hEbip).trans hEcard)

end Erdos74.Hook32

#print axioms Erdos74.Hook32.edgeBound_of_profile
#print axioms Erdos74.Hook32.EdgeBound.of_injective_hom
#print axioms Erdos74.Hook32.disproof_of_finite_witness

/- Bounded finite bipartization obstructions in every non-four-colorable
finite graph, supplying the exact original-statement hook. -/

open SimpleGraph

namespace Erdos74

universe u

/-- Failure of four-colorability forces an actual finite subgraph with a
bounded number of vertices and a positive lower bound on every bipartizing deletion. -/
theorem finite_witness_of_not_colorable_four (V : Type u) [Fintype V]
    (G : SimpleGraph V) (hnot : ¬ G.Colorable 4) :
    ∃ (A : G.Subgraph) (d : ℕ), 0 < d ∧ A.verts.Finite ∧
      A.verts.ncard ≤ parityWitnessBound d ∧
      ∀ E : Set (Sym2 V), E ⊆ A.edgeSet → (A.deleteEdges E).coe.IsBipartite →
        d ≤ E.ncard := by
  classical
  obtain ⟨i, hi⟩ :=
    exists_scale_without_small_parity_signature G (sparsePotentialProperty G) hnot
  have h_no : ∀ D : Finset (Sym2 V), D.card < parityBudget i →
      ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length ≤ parityLength i ∧
        signedWalkSum (edgeIndicator D) p ≠ (p.length : ZMod 2) := by
    intro D hD
    let D' := D.filter (fun e => e ∈ G.edgeSet)
    have hnot' : ¬ ShortParitySignature G (parityLength i) D' :=
      hi D' ((Finset.card_filter_le _ _).trans_lt hD)
    have h_edges : ∀ e ∈ D', e ∈ G.edgeSet := by
      intro e he
      exact (Finset.mem_filter.mp he).2
    have hbad : ¬ (∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≤ parityLength i →
        signedWalkSum (edgeIndicator D') p = (p.length : ZMod 2)) :=
      fun hp => hnot' ⟨h_edges, hp⟩
    push Not at hbad
    obtain ⟨v, p, hp, hpL, hne⟩ := hbad
    refine ⟨v, p, hp, hpL, ?_⟩
    have heq : signedWalkSum (edgeIndicator D') p = signedWalkSum (edgeIndicator D) p := by
      unfold signedWalkSum
      congr 1
      apply List.map_congr_left
      intro e he
      have heG := p.edges_subset_edgeSet he
      simp [edgeIndicator, D', heG]
    exact fun he => hne (heq.trans he)
  obtain ⟨A, hAfin, hAsize, hAdefect⟩ := exists_finite_parity_kernel h_no
  refine ⟨A, parityBudget i, parityBudget_pos i, hAfin,
    hAsize.trans (twice_parity_branching_size_le i), ?_⟩
  intro E hEA hEbip
  exact hAdefect E ((Hook32.finite_edges A hAfin).subset hEA) hEbip

end Erdos74

theorem Erdos74.erdos_74.disproof : ¬ (type_of% @Erdos74.erdos_74) := by
  exact Erdos74.Hook32.disproof_of_finite_witness Erdos74.parityWitnessBound
    Erdos74.finite_witness_of_not_colorable_four
