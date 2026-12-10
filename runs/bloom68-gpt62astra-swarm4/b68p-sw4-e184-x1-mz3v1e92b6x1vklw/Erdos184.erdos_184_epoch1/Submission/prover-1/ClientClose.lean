import Submission.Bipartite
import FormalConjecturesUtil

/-!
# Closing client paths and saturating a set of vertices

`Routed S p q` packages the path and separation hypotheses. `close_of_edge_count`
pays for leftover edges of a tiny graph as singles. `close_of_fits` instead reuses
a disjoint decomposition, and `close_of_marginal` handles known marginal costs.
If the internal edges are already covered, use `saturate_of_internal` directly.

All unions and the cut remainder live on the **original** vertex type. The cost
of the final cut is `2 * Fintype.card V`, once, regardless of the number of paths.
-/

namespace EG.Close

open SimpleGraph

variable {V : Type*} {G H K : SimpleGraph V}

/- Reusing edge decompositions in another ambient graph. -/

/-- Change only the ambient graph, keeping the actual vertices and adjacency of the piece. -/
private def rebase (X : G.Subgraph) (h : X.spanningCoe ≤ H) : H.Subgraph where
  verts := X.verts
  Adj := X.Adj
  adj_sub := @h
  edge_vert := X.edge_vert
  symm := X.symm

private def liftPiece (h : G ≤ H) (X : G.Subgraph) : H.Subgraph :=
  rebase X (X.spanningCoe_le.trans h)

open scoped Classical in
private theorem disjoint_liftPieces (h : G ≤ H) {D : Finset G.Subgraph}
    (hd : G.IsDecomposition D) :
    Set.PairwiseDisjoint (↑(D.image (liftPiece h)) : Set H.Subgraph) (·.edgeSet) := by
  intro X hx Y hy hxy
  obtain ⟨X', hx', rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨Y', hy', rfl⟩ := Finset.mem_image.mp hy
  exact hd.1 hx' hy' (fun he => hxy (congrArg _ he))

open scoped Classical in
private theorem cover_liftPieces (h : G ≤ H) {D : Finset G.Subgraph}
    (hd : G.IsDecomposition D) : (⋃ X ∈ D.image (liftPiece h), X.edgeSet) = G.edgeSet := by
  rw [← hd.2]
  ext e
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, he⟩
    exact ⟨X, hX, he⟩
  · rintro ⟨X, hX, he⟩
    exact ⟨_, ⟨X, hX, rfl⟩, he⟩

section FiniteGraphs

variable [Fintype V]

/-- An instance-independent piece predicate. Rebasing preserves it definitionally. -/
private def Good (X : G.Subgraph) : Prop :=
  (X.coe.Connected ∧ ∀ v : X.verts, (X.neighborSet (v : V)).ncard = 2) ∨ X.edgeSet.ncard = 1

/-- Conversion works with *any* local-finiteness and edge-enumeration instances, in
particular the ones fixed inside `Fits`. -/
private theorem good_iff (X : G.Subgraph) [X.coe.LocallyFinite] [Fintype X.coe.edgeSet] :
    Good X ↔ (X.coe.Connected ∧ X.coe.IsRegularOfDegree 2) ∨ X.coe.edgeFinset.card = 1 := by
  classical
  have deg (v : X.verts) : X.coe.degree v = (X.neighborSet (v : V)).ncard := by
    rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  have edges : X.coe.edgeFinset.card = X.edgeSet.ncard := by
    rw [← card_edgeSet, Set.fintypeCard_eq_ncard, ← X.image_coe_edgeSet_coe,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  simp only [Good, IsRegularOfDegree, deg, edges]

private theorem fits_iff {k : ℕ} : Fits G k ↔
    ∃ D : Finset G.Subgraph, (∀ X ∈ D, Good X) ∧ G.IsDecomposition D ∧ D.card ≤ k := by
  classical
  constructor
  · rintro ⟨D, hD, hd, hc⟩
    exact ⟨D, fun X hX => (good_iff X).2 (hD X hX), hd, hc⟩
  · rintro ⟨D, hD, hd, hc⟩
    exact ⟨D, fun X hX => (good_iff X).1 (hD X hX), hd, hc⟩

/-- A cost bound can be weakened (no monotonicity in the graph is asserted). -/
theorem fits_mono {a b : ℕ} (h : Fits G a) (hab : a ≤ b) : Fits G b := by
  obtain ⟨D, hD, hd, hcard⟩ := h
  exact ⟨D, hD, hd, hcard.trans hab⟩

/-- Edge-disjoint joins add costs. The two graphs may have common vertices. -/
theorem fits_sup {a b : ℕ} (dd : Disjoint G H) (hG : Fits G a) (hH : Fits H b) :
    Fits (G ⊔ H) (a + b) := by
  classical
  apply fits_iff.2
  obtain ⟨D, hD, hd, ld⟩ := fits_iff.1 hG
  obtain ⟨T, hT, ht, lt⟩ := fits_iff.1 hH
  let A := D.image (liftPiece (show G ≤ G ⊔ H from le_sup_left))
  let B := T.image (liftPiece (show H ≤ G ⊔ H from le_sup_right))
  refine ⟨A ∪ B, ?_, ⟨?_, ?_⟩, (Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans ld) (Finset.card_image_le.trans lt))⟩
  · intro X hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp h
      exact hD Y hY
    · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp h
      exact hT Y hY
  · rw [Finset.coe_union]
    apply Set.PairwiseDisjoint.union (disjoint_liftPieces _ hd) (disjoint_liftPieces _ ht)
    intro X hx Y hy _
    obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp hy
    exact (disjoint_edgeSet.mpr dd).mono X.edgeSet_subset Y.edgeSet_subset
  · rw [Finset.set_biUnion_union, cover_liftPieces _ hd, cover_liftPieces _ ht, edgeSet_sup]

/-- A family of good pieces gives a decomposition of their spanning union. This
uses an image of `univ`, so it also works for an empty index type. -/
private theorem fits_of_pieces {I : Type*} [Fintype I] (X : I → G.Subgraph)
    (hX : ∀ i, Good (X i)) (hd : Pairwise (fun i j => Disjoint (X i).edgeSet (X j).edgeSet)) :
    Fits (⨆ i, (X i).spanningCoe) (Fintype.card I) := by
  classical
  let J := ⨆ i, (X i).spanningCoe
  let Y (i : I) : J.Subgraph := rebase (X i) (le_iSup (fun j => (X j).spanningCoe) i)
  apply fits_iff.2
  refine ⟨Finset.univ.image Y, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans_eq Finset.card_univ⟩
  · intro Z hZ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hZ
    exact hX i
  · intro A hA B hB hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    exact hd (fun he => hne (congrArg Y he))
  · rw [edgeSet_iSup]
    ext e
    simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop,
      Subgraph.edgeSet_spanningCoe]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, he⟩
      exact ⟨i, he⟩
    · rintro ⟨i, he⟩
      exact ⟨Y i, ⟨i, rfl⟩, he⟩

/-- A graph can always be paid for using one singleton piece per edge. -/
theorem fits_singles (G : SimpleGraph V) [Fintype G.edgeSet] : Fits G G.edgeFinset.card := by
  classical
  have h : ∀ e : G.edgeSet, ∃ X : G.Subgraph, X.edgeSet = {e.val} := by
    rintro ⟨⟨x, y⟩, hxy⟩
    exact ⟨G.subgraphOfAdj hxy, edgeSet_subgraphOfAdj hxy⟩
  choose X hX using h
  have hu : (⨆ e, (X e).spanningCoe) = G := by
    apply edgeSet_inj.mp
    rw [edgeSet_iSup]
    simp_rw [Subgraph.edgeSet_spanningCoe, hX]
    ext e
    simp
  have hd : Pairwise (fun i j => Disjoint (X i).edgeSet (X j).edgeSet) := by
    intro i j hij
    simpa [hX] using (fun he => hij (Subtype.ext he) : i.val ≠ j.val)
  have hfit := fits_of_pieces X (fun e => Or.inr (by rw [hX, Set.ncard_singleton])) hd
  rwa [hu, card_edgeSet] at hfit

/- One bipartite remainder, with no routing hypotheses. -/

/-- Unused edges of `G` with exactly one endpoint in `S`. -/
def cutRemainder (S : Set V) (G H : SimpleGraph V) : SimpleGraph V :=
  (G \ H).between S Sᶜ

/-- Retain `H`, adding only the remaining cut edges. -/
def saturate (S : Set V) (G H : SimpleGraph V) : SimpleGraph V := H ⊔ cutRemainder S G H

omit [Fintype V] in
theorem saturate_le (S : Set V) (hHG : H ≤ G) : saturate S G H ≤ G :=
  sup_le hHG (between_le.trans sdiff_le)

omit [Fintype V] in
theorem saturate_incident (S : Set V)
    (hinternal : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj x y) :
    ∀ x ∈ S, ∀ y, G.Adj x y → (saturate S G H).Adj x y := by
  intro x hx y hxy
  by_cases h : H.Adj x y
  · exact Or.inl h
  · exact Or.inr ⟨⟨hxy, h⟩, Or.inl ⟨hx, fun hy => h (hinternal x hx y hy hxy)⟩⟩

omit [Fintype V] in
theorem le_saturate (S : Set V) (G H : SimpleGraph V) : H ≤ saturate S G H := le_sup_left

omit [Fintype V] in
/-- Saturation has no effect on edges with both endpoints outside the client set. -/
theorem saturate_adj_outside {S : Set V} {x y : V} (hx : x ∉ S) (hy : y ∉ S) :
    (saturate S G H).Adj x y ↔ H.Adj x y := by
  simp [saturate, cutRemainder, between_adj, hx, hy]

/-- Membership in `S` gives a Boolean colouring of the whole cut remainder. -/
theorem fits_cutRemainder (S : Set V) (G H : SimpleGraph V) :
    Fits (cutRemainder S G H) (2 * Fintype.card V) := by
  classical
  apply bipartiteFits _ (fun x => decide (x ∈ S))
  intro x y h
  rcases h.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact by simp [hx, show y ∉ S from hy]
  · exact by simp [show x ∉ S from hx, hy]

theorem fits_saturate (S : Set V) {k : ℕ} (hFit : Fits H k) :
    Fits (saturate S G H) (k + 2 * Fintype.card V) :=
  fits_sup (disjoint_sdiff_self_right.mono_right between_le) hFit (fits_cutRemainder S G H)

/-- Saturate `S` as soon as all of its internal edges are paid for in a graph `H ≤ G`.
There are no assumptions about the edges of `H` outside `S`. -/
theorem saturate_of_internal (S : Set V) (hHG : H ≤ G) {k : ℕ} (hFit : Fits H k)
    (hinternal : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj x y) :
    ∃ P : SimpleGraph V, P ≤ G ∧ (∀ x ∈ S, ∀ y, G.Adj x y → P.Adj x y) ∧
      Fits P (k + 2 * Fintype.card V) :=
  ⟨saturate S G H, saturate_le S hHG, saturate_incident S hinternal, fits_saturate S hFit⟩

end FiniteGraphs

/- From paths and connectors to actual simple cycles. -/

private theorem start_not_mem_tail {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    u ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at h
  exact h.1

/-- Close the *given* path, without trimming or replacing it. The only possible
common vertices are the two terminals. Length at least two for the connector
rules out cycling back along the same single edge. -/
theorem isCycle_append_reverse {u v : V} {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (hqLong : 2 ≤ q.length) (hcommon : ∀ x ∈ p.support, x ∈ q.support → x = u ∨ x = v) :
    (p.append q.reverse).IsCycle := by
  have hl : 1 < q.reverse.length := by rw [Walk.length_reverse]; omega
  refine hp.isCycle_append hq.reverse (List.disjoint_left.mpr ?_) (Or.inr hl)
  intro x hpx hqx
  have hxq : x ∈ q.support := by simpa using (List.mem_of_mem_tail hqx : x ∈ q.reverse.support)
  rcases hcommon x (List.mem_of_mem_tail hpx) hxq with rfl | rfl
  · exact start_not_mem_tail hp hpx
  · exact start_not_mem_tail hq.reverse hqx

/-- Adapter from the positional version of “every interior vertex is outside `S`”
to the support-based field of `Routed`. -/
theorem outside_of_interior_getVert (S : Set V) {u v : V} {q : G.Walk u v}
    (hout : ∀ j, 0 < j → j < q.length → q.getVert j ∉ S) :
    ∀ x ∈ q.support, x ∈ S → x = u ∨ x = v := by
  intro x hx hS
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  rcases eq_or_ne j 0 with rfl | hj₀
  · exact Or.inl q.getVert_zero
  rcases hj.eq_or_lt with rfl | hj'
  · exact Or.inr q.getVert_length
  · exact (hout j (Nat.pos_of_ne_zero hj₀) hj' hS).elim

/-- A long simple connector whose client vertices can only be its terminals has
no client-client edge. In particular this covers length-one client paths. -/
theorem not_mem_connector (S : Set V) {u v : V} {q : G.Walk u v} (hq : q.IsPath)
    (hqLong : 2 ≤ q.length) (hout : ∀ x ∈ q.support, x ∈ S → x = u ∨ x = v)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) : s(x, y) ∉ q.edgeSet := by
  intro he
  have hx' := hout x (q.fst_mem_support_of_mem_edges he) hx
  have hy' := hout y (q.snd_mem_support_of_mem_edges he) hy
  have hne := (q.adj_of_mem_edges he).ne
  have heq : s(x, y) = s(u, v) := by
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact (hne rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hne rfl).elim
  have hOne := hq.length_eq_one_of_mem_edges (heq ▸ he : s(u, v) ∈ q.edges)
  omega

/-- A convenient way to discharge connector avoidance for an already-paid graph
supported in the client set. -/
theorem disjoint_connector_of_support (S : Set V) (hKS : K.support ⊆ S) {u v : V}
    {q : G.Walk u v} (hq : q.IsPath) (hqLong : 2 ≤ q.length)
    (hout : ∀ x ∈ q.support, x ∈ S → x = u ∨ x = v) : Disjoint K.edgeSet q.edgeSet := by
  apply Set.disjoint_left.mpr
  rintro ⟨x, y⟩ (he : K.Adj x y)
  exact not_mem_connector S hq hqLong hout (hKS he.mem_support_left) (hKS he.mem_support_right)

variable {I : Type*} {src dst : I → V}

/-- The spanning union of the actual edges in a family of walks. -/
noncomputable def walkUnion (w : ∀ i, G.Walk (src i) (dst i)) : SimpleGraph V :=
  ⨆ i, (w i).toSubgraph.spanningCoe

theorem walkUnion_le (w : ∀ i, G.Walk (src i) (dst i)) : walkUnion w ≤ G :=
  iSup_le (fun i => (w i).toSubgraph.spanningCoe_le)

theorem edgeSet_walkUnion (w : ∀ i, G.Walk (src i) (dst i)) :
    (walkUnion w).edgeSet = ⋃ i, (w i).edgeSet := by
  simp only [walkUnion, edgeSet_iSup, Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph]

/-- A family of pairwise edge-disjoint simple cycles costs at most its index count.
Connectedness and regularity are taken on the walk subgraph, not its spanning
coercion (which can have isolated vertices). -/
theorem fits_cycleUnion [Fintype V] [Fintype I] (w : ∀ i, G.Walk (src i) (src i))
    (hc : ∀ i, (w i).IsCycle) (hd : Pairwise (fun i j => Disjoint (w i).edgeSet (w j).edgeSet)) :
    Fits (walkUnion w) (Fintype.card I) := by
  apply fits_of_pieces (fun i => (w i).toSubgraph)
  · intro i
    exact Or.inl ⟨(w i).toSubgraph_connected.coe, fun v =>
      (hc i).ncard_neighborSet_toSubgraph_eq_two ((w i).mem_verts_toSubgraph.mp v.property)⟩
  · simpa only [Walk.edgeSet_toSubgraph] using hd

/-- Certificate for a family of routed client paths. No vertex-disjointness is
required across different indices. The connector length and simplicity already
force distinct terminals, so a separate `0 < (p i).length` field is unnecessary. -/
structure Routed (S : Set V) (p q : ∀ i, G.Walk (src i) (dst i)) : Prop where
  pathP : ∀ i, (p i).IsPath
  pathQ : ∀ i, (q i).IsPath
  longQ : ∀ i, 2 ≤ (q i).length
  inside : ∀ i x, x ∈ (p i).support → x ∈ S
  outside : ∀ i x, x ∈ (q i).support → x ∈ S → x = src i ∨ x = dst i
  disjointP : Pairwise (fun i j => Disjoint (p i).edgeSet (p j).edgeSet)
  disjointQ : Pairwise (fun i j => Disjoint (q i).edgeSet (q j).edgeSet)

variable {S : Set V} {p q : ∀ i, G.Walk (src i) (dst i)}

theorem Routed.src_ne_dst (h : Routed S p q) (i : I) : src i ≠ dst i := by
  intro he
  have hz := ((h.pathQ i).nil_iff_eq.mpr he).length_eq_zero
  have hl := h.longQ i
  omega

theorem Routed.length_pos (h : Routed S p q) (i : I) : 0 < (p i).length :=
  Nat.pos_of_ne_zero (fun hz => h.src_ne_dst i (Walk.eq_of_length_eq_zero hz))

/-- The closed walk for index `i` is a simple cycle. -/
theorem Routed.isCycle (h : Routed S p q) (i : I) : ((p i).append (q i).reverse).IsCycle :=
  isCycle_append_reverse (h.pathP i) (h.pathQ i) (h.longQ i)
    (fun x hpx hqx => h.outside i x hqx (h.inside i x hpx))

/-- Separation of client vertices and connector interiors gives avoidance for
*all* client/connector pairs, including the pair at the same index. -/
theorem Routed.disjointPQ (h : Routed S p q) (i j : I) :
    Disjoint (p i).edgeSet (q j).edgeSet := by
  apply Set.disjoint_left.mpr
  rintro ⟨x, y⟩ he
  exact not_mem_connector S (h.pathQ j) (h.longQ j) (h.outside j)
    (h.inside i x ((p i).fst_mem_support_of_mem_edges he))
    (h.inside i y ((p i).snd_mem_support_of_mem_edges he))

/-- The cycles are edge-disjoint, not merely their two constituent families. -/
theorem Routed.disjoint_cycles (h : Routed S p q) : Pairwise (fun i j =>
    Disjoint ((p i).append (q i).reverse).edgeSet ((p j).append (q j).reverse).edgeSet) := by
  intro i j hij
  simp only [Walk.edgeSet_append, Walk.edgeSet_reverse, Set.disjoint_union_left,
    Set.disjoint_union_right]
  exact ⟨⟨h.disjointP hij, (h.disjointPQ j i).symm⟩, ⟨h.disjointPQ i j, h.disjointQ hij⟩⟩

/-- Spanning union of the closed client cycles, before adding `K` or the final cut. -/
noncomputable def closedUnion (p q : ∀ i, G.Walk (src i) (dst i)) : SimpleGraph V :=
  walkUnion (fun i => (p i).append (q i).reverse)

theorem closedUnion_le (p q : ∀ i, G.Walk (src i) (dst i)) : closedUnion p q ≤ G :=
  walkUnion_le _

theorem edgeSet_closedUnion (p q : ∀ i, G.Walk (src i) (dst i)) :
    (closedUnion p q).edgeSet = ⋃ i, ((p i).edgeSet ∪ (q i).edgeSet) := by
  simp only [closedUnion, edgeSet_walkUnion, Walk.edgeSet_append, Walk.edgeSet_reverse]

theorem Routed.fits_closedUnion [Fintype V] [Fintype I] (h : Routed S p q) :
    Fits (closedUnion p q) (Fintype.card I) := fits_cycleUnion _ h.isCycle h.disjoint_cycles

theorem closedUnion_adj {x y : V} : (closedUnion p q).Adj x y ↔
    ∃ i, s(x, y) ∈ (p i).edgeSet ∨ s(x, y) ∈ (q i).edgeSet := by
  rw [← mem_edgeSet, edgeSet_closedUnion, Set.mem_iUnion]
  rfl

/-- Per-path avoidance is enough to join a pre-existing paid graph to the cycle family. -/
theorem disjoint_closedUnion (hKp : ∀ i, Disjoint K.edgeSet (p i).edgeSet)
    (hKq : ∀ i, Disjoint K.edgeSet (q i).edgeSet) : Disjoint K (closedUnion p q) := by
  apply disjoint_edgeSet.mp
  rw [edgeSet_closedUnion, Set.disjoint_iUnion_right]
  exact fun i => Set.disjoint_union_right.mpr ⟨hKp i, hKq i⟩

section Assembly

variable [Fintype V] [Fintype I] {kTiny : ℕ}

/-- If `K` overlaps the routed edges, only its *remaining* edges need to fit.
In particular this proof never uses a (false) general downward-closure rule for `Fits`. -/
theorem Routed.fits_with_marginal (h : Routed S p q) (hFit : Fits (K \ closedUnion p q) kTiny) :
    Fits (K ⊔ closedUnion p q) (kTiny + Fintype.card I) := by
  have hs := fits_sup disjoint_sdiff_self_left hFit h.fits_closedUnion
  rwa [sdiff_sup_self] at hs

/-- General gluing theorem: `K` accounts for the internal client edges not in a
client path. Overlaps are permitted if the marginal graph `K \ closedUnion p q`
is already paid for. The witness is `saturate S G (K ⊔ closedUnion p q)`. -/
theorem close_of_marginal (S : Set V) (p q : ∀ i, G.Walk (src i) (dst i))
    (h : Routed S p q) (hKG : K ≤ G) (hFit : Fits (K \ closedUnion p q) kTiny)
    (hinternal : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → K.Adj x y ∨ ∃ i, s(x, y) ∈ (p i).edgeSet) :
    ∃ P : SimpleGraph V, P ≤ G ∧ (∀ x ∈ S, ∀ y, G.Adj x y → P.Adj x y) ∧
      Fits P (kTiny + Fintype.card I + 2 * Fintype.card V) := by
  apply saturate_of_internal S (sup_le hKG (closedUnion_le p q)) (h.fits_with_marginal hFit)
  intro x hx y hy he
  rcases hinternal x hx y hy he with hK | ⟨i, hi⟩
  · exact Or.inl hK
  · exact Or.inr (closedUnion_adj.mpr ⟨i, Or.inl hi⟩)

/-- Use a previously decomposed, edge-disjoint graph `K`. No support assumption
is needed on `K`; for a `K` supported in `S`, `disjoint_connector_of_support`
supplies `hKq`. -/
theorem close_of_fits (S : Set V) (p q : ∀ i, G.Walk (src i) (dst i))
    (h : Routed S p q) (hKG : K ≤ G) (hFit : Fits K kTiny)
    (hKp : ∀ i, Disjoint K.edgeSet (p i).edgeSet) (hKq : ∀ i, Disjoint K.edgeSet (q i).edgeSet)
    (hinternal : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → K.Adj x y ∨ ∃ i, s(x, y) ∈ (p i).edgeSet) :
    ∃ P : SimpleGraph V, P ≤ G ∧ (∀ x ∈ S, ∀ y, G.Adj x y → P.Adj x y) ∧
      Fits P (kTiny + Fintype.card I + 2 * Fintype.card V) :=
  close_of_marginal S p q h hKG (by rwa [(disjoint_closedUnion hKp hKq).sdiff_eq_left]) hinternal

/-- Tiny-edge version. Even if an edge of `K` occurs in a routed path or
connector, it is not charged twice. Set `kTiny := c * Fintype.card V` for a
linear edge budget. -/
theorem close_of_edge_count (S : Set V) (p q : ∀ i, G.Walk (src i) (dst i))
    (h : Routed S p q) (hKG : K ≤ G) [Fintype K.edgeSet] (hTiny : K.edgeFinset.card ≤ kTiny)
    (hinternal : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → K.Adj x y ∨ ∃ i, s(x, y) ∈ (p i).edgeSet) :
    ∃ P : SimpleGraph V, P ≤ G ∧ (∀ x ∈ S, ∀ y, G.Adj x y → P.Adj x y) ∧
      Fits P (kTiny + Fintype.card I + 2 * Fintype.card V) := by
  classical
  apply close_of_marginal S p q h hKG _ hinternal
  exact fits_mono (fits_singles _) ((Finset.card_le_card (edgeFinset_mono sdiff_le)).trans hTiny)

end Assembly
end EG.Close
