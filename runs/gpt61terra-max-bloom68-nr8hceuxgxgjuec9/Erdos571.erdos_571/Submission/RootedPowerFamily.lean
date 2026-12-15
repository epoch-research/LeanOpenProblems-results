import Submission.RootedPower
import Submission.TreeCountGraphExtremal

/-!
# The disjoint power inside the exact overlap family

The finite family in `TreeCountGraphFamily` distinguishes actual copied
subgraphs, not just labelled maps.  Distinct power copies have different
vertex images as soon as there is a nonroot, so the disjoint power is one
of those exact unions (after an explicit `Fin` relabelling).

Avoiding a family is stronger than avoiding this single family member.  Thus
the corresponding extremal-number inequality goes from the family extremal
number **up** to the single-graph extremal number, not conversely.
-/

open Finset
open scoped Classical
open E571TreeCount

namespace E571RootedPower

variable {W X V : Type*} [Fintype W] [DecidableEq W]

/-- Relabelling by an injection preserves the edge union exactly. -/
theorem overlapGraph_map (T : SimpleGraph W) {p : ℕ} (fs : Fin p → (W ↪ X))
    (e : X ↪ V) :
    (overlapGraph T fs).map e = overlapGraph T (fun i => (fs i).trans e) := by
  ext x y
  rw [SimpleGraph.map_adj e]
  constructor
  · rintro ⟨x', y', ⟨i, a, b, hab, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨i, a, b, hab, rfl, rfl⟩
  · rintro ⟨i, a, b, hab, rfl, rfl⟩
    exact ⟨fs i a, fs i b, ⟨i, a, b, hab, rfl, rfl⟩, rfl, rfl⟩

/-- The canonical copies remain distinct as *vertex sets*, even after any
injective relabelling.  Consequently they are distinct as graph copies, not
merely as parametrisations. -/
theorem vertexImages_injective (U : Finset W) (p : ℕ)
    (h : p ≤ 1 ∨ U.Nonempty) [DecidableEq V] (e : Vertex U p ↪ V) :
    Function.Injective (fun i => vertexImage (e ∘ vertexCopy U p i)) := by
  classical
  rcases h with hp | hU
  · intro i j _
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  · obtain ⟨w, hw⟩ := hU
    intro i j hij
    have hi : e (vertexCopy U p i w) ∈ vertexImage (e ∘ vertexCopy U p i) := by
      exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
    change vertexImage (e ∘ vertexCopy U p i) = vertexImage (e ∘ vertexCopy U p j) at hij
    rw [hij] at hi
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hi
    have hvi : vertexCopy U p j v = vertexCopy U p i w := e.injective hv
    have hh := (vertexCopy_eq_iff U p j i v w).mp hvi
    have hvU : v ∈ U := by simpa only [hh.1] using hw
    rcases hh.2 with hnot | hji
    · exact (hnot hvU).elim
    · exact hji.symm

/-- In particular the canonical copies have distinct vertex/edge signatures. -/
theorem graphSignatures_injective (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (h : p ≤ 1 ∨ U.Nonempty) [DecidableEq V] (e : Vertex U p ↪ V) :
    Function.Injective (fun i => graphSignature T (e ∘ vertexCopy U p i)) := by
  intro i j hij
  apply vertexImages_injective U p h e
  exact congrArg Prod.fst hij

/-- The canonical copies are genuinely different subgraphs in mathlib's
`Copy.toSubgraph` API. -/
theorem canonicalCopy_subgraph_injective (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (h : p ≤ 1 ∨ U.Nonempty) :
    Function.Injective (fun i => (canonicalCopy T U p i).toSubgraph) := by
  classical
  intro i j hij
  have hsig := (graphSignature_eq_iff_toSubgraph_eq T (graph T U p)
    (canonicalCopy T U p i) (canonicalCopy T U p j)).mpr hij
  have hc (k : Fin p) : (canonicalCopy T U p k : W → Vertex U p) = vertexCopy U p k := by
    funext w
    rfl
  rw [hc i, hc j] at hsig
  apply graphSignatures_injective T U p h (Function.Embedding.refl (Vertex U p))
  simpa only [Function.Embedding.coe_refl, Function.id_comp] using hsig

/-- The actual subgraphs represented by the labelled copies in one ordered
root fibre.  Reparametrisations of the same vertex/edge subgraph are counted
only once. -/
noncomputable def tupleSubgraphCopies [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) (G : SimpleGraph V) (U : Finset W) (root : Root U → V) :
    Finset G.Subgraph :=
  (tupleCopies T G U root).image (fun f => f.toSubgraph)

/-- Actual subgraphs in a fibre indexed by `Fin` of the number of roots. -/
noncomputable def orderedTupleSubgraphCopies [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) (G : SimpleGraph V) (U : Finset W)
    (root : Fin (Fintype.card (Root U)) → V) : Finset G.Subgraph :=
  tupleSubgraphCopies T G U (root ∘ Fintype.equivFin (Root U))

/-- Counting actual graph copies can only decrease the labelled-fibre count. -/
theorem tupleSubgraphCopies_card_le [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) (G : SimpleGraph V) (U : Finset W) (root : Root U → V) :
    (tupleSubgraphCopies T G U root).card ≤ (tupleCopies T G U root).card :=
  Finset.card_image_le

/-- A power copy supplies `p` different actual subgraphs with the same
ordered roots, not just `p` different parametrisations. -/
theorem card_tupleSubgraphCopies_ge_of_power_copy [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) (G : SimpleGraph V) (U : Finset W) (p : ℕ)
    (h : p ≤ 1 ∨ U.Nonempty) (g : (graph T U p).Copy G) :
    ∃ root : Root U → V, p ≤ (tupleSubgraphCopies T G U root).card := by
  classical
  let root : Root U → V := fun r => g (Sum.inl r)
  let copies (i : Fin p) : T.Copy G := g.comp (canonicalCopy T U p i)
  have hmem (i : Fin p) : copies i ∈ tupleCopies T G U root := by
    apply (mem_tupleCopies T G U root (copies i)).mpr
    intro r
    change g (vertexCopy U p i r.val) = g (Sum.inl r)
    rw [vertexCopy_root U p i r.val r.property]
  have hfun (i : Fin p) : (copies i : W → V) = g.toEmbedding ∘ vertexCopy U p i := by
    funext w
    rfl
  have hinj : Function.Injective (fun i => (copies i).toSubgraph) := by
    intro i j hij
    apply graphSignatures_injective T U p h g.toEmbedding
    have hsig := (graphSignature_eq_iff_toSubgraph_eq T G (copies i) (copies j)).mpr hij
    rw [hfun i, hfun j] at hsig
    exact hsig
  have hsub (i : Fin p) : (copies i).toSubgraph ∈ tupleSubgraphCopies T G U root := by
    exact Finset.mem_image.mpr ⟨copies i, hmem i, rfl⟩
  let e : Fin p → ↥(tupleSubgraphCopies T G U root) := fun i => ⟨(copies i).toSubgraph, hsub i⟩
  have he : Function.Injective e := by
    intro i j hij
    exact hinj (congrArg Subtype.val hij)
  refine ⟨root, ?_⟩
  have hc := Fintype.card_le_of_injective e he
  simpa only [Fintype.card_fin, Fintype.card_coe] using hc

/-- Even the weaker hypothesis of fewer than `p` distinct *subgraphs* per
root tuple suffices to forbid the disjoint power. -/
theorem graph_free_of_tupleSubgraphCopies_lt [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) (G : SimpleGraph V) (U : Finset W) (p : ℕ)
    (h : p ≤ 1 ∨ U.Nonempty)
    (hbound : ∀ root : Root U → V, (tupleSubgraphCopies T G U root).card < p) :
    (graph T U p).Free G := by
  rintro ⟨g⟩
  obtain ⟨root, hc⟩ := card_tupleSubgraphCopies_ge_of_power_copy T G U p h g
  exact (not_lt_of_ge hc) (hbound root)

/-- The subgraph-count criterion stated for literally ordered `Fin r`
tuples. -/
theorem graph_free_of_orderedTupleSubgraphCopies_lt [Fintype V] [DecidableEq V]
    (T : SimpleGraph W) (G : SimpleGraph V) (U : Finset W) (p : ℕ)
    (h : p ≤ 1 ∨ U.Nonempty)
    (hbound : ∀ root : Fin (Fintype.card (Root U)) → V,
      (orderedTupleSubgraphCopies T G U root).card < p) :
    (graph T U p).Free G := by
  apply graph_free_of_tupleSubgraphCopies_lt T G U p h
  intro root
  let e := Fintype.equivFin (Root U)
  have hh := hbound (root ∘ e.symm)
  have ht : (root ∘ e.symm) ∘ e = root := by
    funext r
    simp
  change (tupleSubgraphCopies T G U ((root ∘ e.symm) ∘ e)).card < p at hh
  simpa only [ht] using hh

/-- There are at most `p * |V(T)|` power vertices when `p` is positive. -/
theorem vertex_card_le (U : Finset W) (p : ℕ) (hp : 0 < p) :
    Fintype.card (Vertex U p) ≤ p * Fintype.card W := by
  let f : Fin p × W → Vertex U p := fun iw => vertexCopy U p iw.1 iw.2
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨i, w, hw⟩ := vertexCopy_covers U p hp x
    exact ⟨(i, w), hw⟩
  have hc := Fintype.card_le_of_surjective f hf
  simpa only [Fintype.card_prod, Fintype.card_fin] using hc

/-- A concrete member-label for the power: use `Fin` of its exact vertex
cardinality, not a graph merely containing it. -/
noncomputable def packed (T : SimpleGraph W) (U : Finset W) (p : ℕ) (hp : 0 < p) :
    PackedGraphs (p * Fintype.card W) :=
  ⟨⟨Fintype.card (Vertex U p), Nat.lt_succ_of_le (vertex_card_le U p hp)⟩,
    (graph T U p).map (Fintype.equivFin (Vertex U p))⟩

/-- The `Fin`-labelled graph in `packed` is isomorphic to the power. -/
noncomputable def packedIso (T : SimpleGraph W) (U : Finset W) (p : ℕ) (hp : 0 < p) :
    graph T U p ≃g (packed T U p hp).2 :=
  SimpleGraph.Iso.map (Fintype.equivFin (Vertex U p)) (graph T U p)

/-- The `Fin`-labelled representative is bipartite whenever the pattern is. -/
theorem packed_bipartite (T : SimpleGraph W) (U : Finset W) (p : ℕ) (hp : 0 < p)
    (hT : T.IsBipartite) : (packed T U p hp).2.IsBipartite := by
  change ((graph T U p).map (Fintype.equivFin (Vertex U p)).toEmbedding).IsBipartite
  exact (graph_bipartite T U p hT).map (Fintype.equivFin (Vertex U p)).toEmbedding

/-- Relabelling the forbidden graph does not change its extremal number. -/
theorem extremalNumber_power_eq_packed (T : SimpleGraph W) (U : Finset W)
    (p n : ℕ) (hp : 0 < p) :
    SimpleGraph.extremalNumber n (graph T U p) =
      SimpleGraph.extremalNumber n (packed T U p hp).2 :=
  SimpleGraph.extremalNumber_congr_right (packedIso T U p hp)

/-- The exact, genuinely graph-distinct overlap family contains the above
`Fin`-labelled graph.  This includes the one-copy/all-roots case, while for
larger powers the nonroots must be nonempty. -/
theorem packed_mem_graphDistinctFamily (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (hp : 0 < p) (h : p ≤ 1 ∨ U.Nonempty) :
    packed T U p hp ∈ graphDistinctFamily T Uᶜ p := by
  classical
  let e : Vertex U p ≃ Fin (Fintype.card (Vertex U p)) := Fintype.equivFin _
  let fs (i : Fin p) : W ↪ Fin (Fintype.card (Vertex U p)) :=
    (vertexCopy U p i).trans e.toEmbedding
  change IsGraphDistinctOverlapUnion T Uᶜ p
    ((graph T U p).map e.toEmbedding)
  refine ⟨fs, ?_, ?_, ?_, ?_⟩
  · change Function.Injective (fun i => graphSignature T (e.toEmbedding ∘ vertexCopy U p i))
    exact graphSignatures_injective T U p h e.toEmbedding
  · intro i j w hw
    have hwU : w ∉ U := by simpa using hw
    change e (vertexCopy U p i w) = e (vertexCopy U p j w)
    rw [vertexCopy_root U p i w hwU, vertexCopy_root U p j w hwU]
  · intro x
    obtain ⟨i, w, hw⟩ := vertexCopy_covers U p hp (e.symm x)
    refine ⟨i, w, ?_⟩
    change e (vertexCopy U p i w) = x
    rw [hw, e.apply_symm_apply]
  · change (overlapGraph T (vertexCopy U p)).map e.toEmbedding =
      overlapGraph T (fun i => (vertexCopy U p i).trans e.toEmbedding)
    exact overlapGraph_map T (vertexCopy U p) e.toEmbedding

/-- Thus the graph itself is a member of the exact family up to graph
isomorphism, with a specific size-controlled `Fin` representative. -/
theorem exists_graphDistinctFamily_iso (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (hp : 0 < p) (h : p ≤ 1 ∨ U.Nonempty) :
    ∃ K ∈ graphDistinctFamily T Uᶜ p, Nonempty (graph T U p ≃g K.2) :=
  ⟨packed T U p hp, packed_mem_graphDistinctFamily T U p hp h, ⟨packedIso T U p hp⟩⟩

/-- The same concrete member is also in the labelled overlap family. -/
theorem packed_mem_overlapUnionFamily (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (hp : 0 < p) (h : p ≤ 1 ∨ U.Nonempty) :
    packed T U p hp ∈ overlapUnionFamily T Uᶜ p :=
  graphDistinctFamily_subset T Uᶜ p (packed_mem_graphDistinctFamily T U p hp h)

/-- For patterns without isolated vertices, every member of the exact
family also has no isolated vertices, even for arbitrary overlaps. -/
theorem graphDistinctFamily_no_isolated (T : SimpleGraph W) (R : Finset W) (p : ℕ)
    (hT : ∀ w, ∃ w', T.Adj w w')
    (K : PackedGraphs (p * Fintype.card W)) (hK : K ∈ graphDistinctFamily T R p) :
    ∀ x, ∃ y, K.2.Adj x y := by
  obtain ⟨fs, _, _, hcover, heq⟩ := hK
  intro x
  obtain ⟨i, w, rfl⟩ := hcover x
  obtain ⟨w', hw⟩ := hT w
  rw [heq]
  exact ⟨fs i w', ⟨i, w, w', hw, rfl, rfl⟩⟩

section Extremal

variable [Fintype V] [DecidableEq V]

/-- A host avoiding every actual overlap-family member avoids the single
power graph. -/
theorem graph_free_of_graphDistinctFamily_free (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (p : ℕ) (hp : 0 < p) (h : p ≤ 1 ∨ U.Nonempty)
    (hfree : ∀ K ∈ graphDistinctFamily T Uᶜ p, K.2.Free G) :
    (graph T U p).Free G := by
  have hk := hfree (packed T U p hp) (packed_mem_graphDistinctFamily T U p hp h)
  exact (SimpleGraph.free_congr_left (packedIso T U p hp)).mpr hk

/-- Pointwise edge monotonicity: every family-free finite host witnesses a
lower bound for the ordinary extremal number of the single power. -/
theorem card_edges_le_extremalNumber_of_family_free (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (p : ℕ) (hp : 0 < p) (h : p ≤ 1 ∨ U.Nonempty)
    (hfree : ∀ K ∈ graphDistinctFamily T Uᶜ p, K.2.Free G) :
    G.edgeFinset.card ≤ SimpleGraph.extremalNumber (Fintype.card V) (graph T U p) := by
  classical
  exact SimpleGraph.card_edgeFinset_le_extremalNumber
    (graph_free_of_graphDistinctFamily_free T G U p hp h hfree)

end Extremal

/-- Extremal-number monotonicity in the correct direction: avoiding the
whole finite family imposes at least as many restrictions as avoiding `T^p`. -/
theorem graphDistinctExtremalNumber_le_power (T : SimpleGraph W) (U : Finset W)
    (p n : ℕ) (hp : 0 < p) (h : p ≤ 1 ∨ U.Nonempty) :
    graphDistinctExtremalNumber T Uᶜ p n ≤ SimpleGraph.extremalNumber n (graph T U p) := by
  classical
  unfold graphDistinctExtremalNumber
  apply Finset.sup_le
  intro G hG
  have hfree : ∀ K ∈ graphDistinctFamily T Uᶜ p, K.2.Free G := by simpa using hG
  have hc := card_edges_le_extremalNumber_of_family_free T G U p hp h hfree
  simpa only [Fintype.card_fin] using hc

/-- The analogous inequality for the family of labelled overlap unions. -/
theorem overlapExtremalNumber_le_power (T : SimpleGraph W) (U : Finset W)
    (p n : ℕ) (hp : 0 < p) (h : p ≤ 1 ∨ U.Nonempty) :
    overlapExtremalNumber T Uᶜ p n ≤ SimpleGraph.extremalNumber n (graph T U p) := by
  classical
  unfold overlapExtremalNumber
  apply Finset.sup_le
  intro G hG
  have hfree : ∀ K ∈ overlapUnionFamily T Uᶜ p, K.2.Free G := by simpa using hG
  have hk := hfree (packed T U p hp) (packed_mem_overlapUnionFamily T U p hp h)
  have hf : (graph T U p).Free G :=
    (SimpleGraph.free_congr_left (packedIso T U p hp)).mpr hk
  have hc := SimpleGraph.card_edgeFinset_le_extremalNumber hf
  simpa only [Fintype.card_fin] using hc

end E571RootedPower
