import Submission.EdgePathExpansion
import Submission.SelectiveCycleErasure

/-!
# Exact edge-path models: degrees and arbitrary cycle-partition lifts

Exact edge coverage implies equality of degrees at every embedded vertex.
Connected 2-regular pieces are converted to literal cyclic walks using their
own edges; extra ambient chords are irrelevant.  Every partition then expands
one-for-one through the *same* already fixed edge-path model.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalGraph PhysicalEdgeExpansion
open scoped Classical

namespace PhysicalEdgeExpansion.EdgePathModel

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable (D : EdgePathModel G H)

/-- The first physical neighbor on the fixed path of a source edge. -/
def firstNeighbor (a : V) : G.neighborSet a → H.neighborSet (D.vertex a) := fun b =>
  ⟨(D.edgePath b.property).snd, (D.edgePath b.property).adj_snd
    (Walk.not_nil_of_ne (D.vertex.injective.ne b.property.ne))⟩

theorem firstNeighbor_injective (a : V) : Function.Injective (D.firstNeighbor a) := by
  intro b c h
  have heq : (D.edgePath b.property).snd = (D.edgePath c.property).snd := congrArg Subtype.val h
  have hb := Walk.mk_start_snd_mem_edges (p := D.edgePath b.property) (Walk.not_nil_of_ne (D.vertex.injective.ne b.property.ne))
  have hc := Walk.mk_start_snd_mem_edges (p := D.edgePath c.property) (Walk.not_nil_of_ne (D.vertex.injective.ne c.property.ne))
  have hed := D.edge_owner_unique b.property c.property hb (by simpa only [heq] using hc)
  rcases Sym2.eq_iff.mp hed with ⟨_, hbc⟩ | ⟨_, hba⟩
  · exact Subtype.ext hbc
  · exact (b.property.ne hba.symm).elim

theorem firstNeighbor_surjective
    (hex : ∀ e ∈ H.edgeSet, ∃ source, D.Owns source e) (a : V) :
    Function.Surjective (D.firstNeighbor a) := by
  intro w
  obtain ⟨source, c, d, h, _, he⟩ := hex s(D.vertex a, w.val) w.property
  have ha := D.branch h a ((D.edgePath h).fst_mem_support_of_mem_edges he)
  rcases ha with ha | ha
  · subst c
    refine ⟨⟨d, h⟩, Subtype.ext ?_⟩
    exact ((D.simple h).eq_snd_of_mem_edges he).symm
  · subst d
    have he' : s(D.vertex a, w.val) ∈ (D.edgePath h.symm).edges := by
      rw [D.reverse h]
      simpa using he
    refine ⟨⟨c, h.symm⟩, Subtype.ext ?_⟩
    exact ((D.simple h.symm).eq_snd_of_mem_edges he').symm

/-- Subdivision preserves the degrees of all retained vertices, including
retained isolates.  No degree property of a quotient is postulated. -/
theorem degree_eq_of_exact [Fintype V] [Fintype W]
    (hex : ∀ e ∈ H.edgeSet, ∃ source, D.Owns source e) (a : V) :
    G.degree a = H.degree (D.vertex a) := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (Equiv.ofBijective (D.firstNeighbor a)
    ⟨D.firstNeighbor_injective a, D.firstNeighbor_surjective hex a⟩)

/-- Exact edge expansion of an even graph is an even simple source graph. -/
theorem even_of_exact [Fintype V] [Fintype W]
    (hex : ∀ e ∈ H.edgeSet, ∃ source, D.Owns source e) (he : EvenGraph H) : EvenGraph G := by
  intro a
  have h := D.degree_eq_of_exact hex a
  convert h ▸ he (D.vertex a) using 1

end PhysicalEdgeExpansion.EdgePathModel

namespace SelectiveScaffold

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- A connected 2-regular graph has a single vertex-simple cyclic walk that
uses exactly all of its edges. -/
theorem cycle_walk_of_connected_regular (hc : IsCycle G) :
    ∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ e, e ∈ p.edges ↔ e ∈ G.edgeSet := by
  have hnot : ¬G.IsAcyclic := by
    intro hf
    have hbot := even_forest_eq_bot hf (evenGraph_of_isCycle hc)
    obtain ⟨v⟩ := hc.1.nonempty
    have hv := hc.2 v
    simp [hbot] at hv
  obtain ⟨a, p, hp⟩ : ∃ a, ∃ p : G.Walk a a, p.IsCycle := by
    simpa only [SimpleGraph.IsAcyclic, not_forall, not_not] using hnot
  have hfull : ∀ x ∈ p.toSubgraph.verts, ∀ y, G.Adj x y → p.toSubgraph.Adj x y := by
    intro x hx y hxy
    have hcard : (p.toSubgraph.neighborSet x).ncard = 2 :=
      hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hx)
    have hcardG : (G.neighborSet x).ncard = 2 := by
      rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
      exact hc.2 x
    have heq := Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
      (show (G.neighborSet x).ncard ≤ (p.toSubgraph.neighborSet x).ncard by omega)
    change y ∈ p.toSubgraph.neighborSet x
    rw [heq]
    exact hxy
  have hvert (x : V) : x ∈ p.toSubgraph.verts :=
    (hc.1 a x).mem_subgraphVerts hfull p.start_mem_verts_toSubgraph
  refine ⟨a, p, hp, ?_⟩
  intro e
  induction e using Sym2.ind with | _ x y =>
    exact ⟨p.adj_of_mem_edges, fun h => Walk.adj_toSubgraph_iff_mem_edges.mp (hfull x (hvert x) y h)⟩

/-- The physical graph-cycle predicate is interchangeable with a literal
vertex-simple walk on the subgraph's own edges. -/
theorem cycle_subgraph_walk (C : G.Subgraph) (hc : IsCycle C.coe) :
    ∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ ∀ e, e ∈ p.edges ↔ e ∈ C.edgeSet := by
  obtain ⟨a, p, hp, hedge⟩ := cycle_walk_of_connected_regular hc
  refine ⟨C.hom a, p.map C.hom, hp.map Subtype.val_injective, ?_⟩
  intro e
  rw [Walk.edges_map, List.mem_map, ← C.image_coe_edgeSet_coe]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, (hedge f).mp hf, rfl⟩
  · rintro ⟨f, hf, he⟩
    exact ⟨f, (hedge f).mpr hf, he⟩

/-- Actual vertex-simple cycles, represented by closed walks, not trails. -/
structure CycleWalk (G : SimpleGraph V) where
  base : V
  walk : G.Walk base base
  simple : walk.IsCycle

/-- A fixed walk on the exact edges of a given connected 2-regular subgraph. -/
noncomputable def cycleWalk (C : G.Subgraph) (hc : IsCycle C.coe) : CycleWalk G where
  base := Classical.choose (cycle_subgraph_walk C hc)
  walk := Classical.choose (Classical.choose_spec (cycle_subgraph_walk C hc))
  simple := (Classical.choose_spec (Classical.choose_spec (cycle_subgraph_walk C hc))).1

theorem cycleWalk_edges (C : G.Subgraph) (hc : IsCycle C.coe) (e : Sym2 V) :
    e ∈ (cycleWalk C hc).walk.edges ↔ e ∈ C.edgeSet :=
  (Classical.choose_spec (Classical.choose_spec (cycle_subgraph_walk C hc))).2 e

variable {W : Type*} [Fintype W] {H : SimpleGraph W} (D : EdgePathModel G H)

/-- Literal walk expansion of a physical source piece.  This choice does not
change the fixed edge paths in `D`. -/
noncomputable def expandedCycle (C : G.Subgraph) (hc : IsCycle C.coe) : CycleWalk H where
  base := D.vertex (cycleWalk C hc).base
  walk := D.expand (cycleWalk C hc).walk
  simple := D.expand_isCycle (cycleWalk C hc).simple

theorem expandedCycle_edges (C : G.Subgraph) (hc : IsCycle C.coe) (e : Sym2 W) :
    e ∈ (expandedCycle D C hc).walk.edges ↔ ∃ source ∈ C.edgeSet, D.Owns source e := by
  rw [expandedCycle, D.mem_expand_edges]
  constructor
  · rintro ⟨x, y, h, hs, he⟩
    exact ⟨s(x, y), (cycleWalk_edges C hc _).mp hs, x, y, h, rfl, he⟩
  · rintro ⟨source, hs, x, y, h, rfl, he⟩
    exact ⟨x, y, h, (cycleWalk_edges C hc _).mpr hs, he⟩

/-- Each original partition index names exactly one expanded physical cycle. -/
noncomputable def liftedPieces (P : Finset G.Subgraph) (hc : ∀ C ∈ P, IsCycle C.coe) :
    Finset H.Subgraph :=
  Finset.univ.image fun C : P => (expandedCycle D C.val (hc C.val C.property)).walk.toSubgraph

theorem expandedCycle_edge_unique {P : Finset G.Subgraph} (hc : ∀ C ∈ P, IsCycle C.coe)
    (hd : IsDecomposition G P) {C B : P} {e : Sym2 W}
    (heC : e ∈ (expandedCycle D C.val (hc C.val C.property)).walk.edges)
    (heB : e ∈ (expandedCycle D B.val (hc B.val B.property)).walk.edges) : C = B := by
  obtain ⟨s, hs, ho⟩ := (expandedCycle_edges D _ _ e).mp heC
  obtain ⟨t, ht, ho'⟩ := (expandedCycle_edges D _ _ e).mp heB
  have hst := D.owns_unique ho ho'
  apply Subtype.ext
  by_contra hne
  exact Set.disjoint_left.mp (hd.1 C.property B.property hne) hs (hst ▸ ht)

/-- No two source cycles collapse to the same physical subgraph. -/
theorem expandedCycle_injective {P : Finset G.Subgraph} (hc : ∀ C ∈ P, IsCycle C.coe)
    (hd : IsDecomposition G P) : Function.Injective
      (fun C : P => (expandedCycle D C.val (hc C.val C.property)).walk.toSubgraph) := by
  intro C B h
  let p := expandedCycle D C.val (hc C.val C.property)
  have he := Walk.mk_start_snd_mem_edges p.simple.not_nil
  apply expandedCycle_edge_unique D hc hd he
  dsimp only at h
  have heS : s(p.base, p.walk.snd) ∈
      (expandedCycle D C.val (hc C.val C.property)).walk.toSubgraph.edgeSet :=
    p.walk.mem_edges_toSubgraph.mpr he
  rw [h] at heS
  exact (Walk.mem_edges_toSubgraph _).mp heS

/-- Exactly one output piece per input piece. -/
theorem liftedPieces_card {P : Finset G.Subgraph} (hc : ∀ C ∈ P, IsCycle C.coe)
    (hd : IsDecomposition G P) : (liftedPieces D P hc).card = P.card := by
  rw [liftedPieces, Finset.card_image_of_injective _ (expandedCycle_injective D hc hd)]
  simp

theorem liftedPieces_cycles (P : Finset G.Subgraph) (hc : ∀ C ∈ P, IsCycle C.coe) :
    ∀ B ∈ liftedPieces D P hc, IsCycle B.coe := by
  intro B hB
  obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hB
  exact walk_isCycle_toSubgraph (expandedCycle D C.val (hc C.val C.property)).simple

/-- Exact physical ownership at the original source-piece index, valid for
*every* source partition through this same model. -/
theorem expanded_partition_ownership
    (hex : ∀ e ∈ H.edgeSet, ∃ source, D.Owns source e)
    {P : Finset G.Subgraph} (hc : ∀ C ∈ P, IsCycle C.coe) (hd : IsDecomposition G P)
    (e : Sym2 W) : e ∈ H.edgeSet ↔
      ∃! C : P, e ∈ (expandedCycle D C.val (hc C.val C.property)).walk.edges := by
  constructor
  · intro he
    obtain ⟨s, ho⟩ := hex e he
    have hs : s ∈ G.edgeSet := by
      obtain ⟨x, y, h, rfl, _⟩ := ho
      exact h
    rw [← hd.2] at hs
    obtain ⟨C, hC, hsC⟩ := Set.mem_iUnion₂.mp hs
    have heC := (expandedCycle_edges D C (hc C hC) e).mpr ⟨s, hsC, ho⟩
    exact ⟨⟨C, hC⟩, heC, fun B heB => expandedCycle_edge_unique D hc hd heB heC⟩
  · rintro ⟨C, heC, _⟩
    exact ((expandedCycle D C.val (hc C.val C.property)).walk).edges_subset_edgeSet heC

/-- Universal one-for-one partition lift, in Mathlib's exact physical
`IsDecomposition` representation. -/
theorem liftedPieces_decomposition
    (hex : ∀ e ∈ H.edgeSet, ∃ source, D.Owns source e)
    {P : Finset G.Subgraph} (hc : ∀ C ∈ P, IsCycle C.coe) (hd : IsDecomposition G P) :
    IsDecomposition H (liftedPieces D P hc) := by
  constructor
  · intro B hB C hC hne
    obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨C', _, rfl⟩ := Finset.mem_image.mp hC
    apply Set.disjoint_left.mpr
    intro e heB heC
    have heq := expandedCycle_edge_unique D hc hd
      ((Walk.mem_edges_toSubgraph _).mp heB) ((Walk.mem_edges_toSubgraph _).mp heC)
    exact hne (by cases heq; rfl)
  · ext e
    constructor
    · rintro he
      obtain ⟨C, _, heC⟩ := Set.mem_iUnion₂.mp he
      exact C.edgeSet_subset heC
    · intro he
      obtain ⟨C, heC, _⟩ := (expanded_partition_ownership D hex hc hd e).mp he
      refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩, ?_⟩
      exact (Walk.mem_edges_toSubgraph _).mpr heC

end SelectiveScaffold
