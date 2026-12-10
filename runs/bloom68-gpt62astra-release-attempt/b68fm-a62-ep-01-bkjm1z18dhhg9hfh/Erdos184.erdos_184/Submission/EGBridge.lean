import Submission.EGBase

/-!
# From encoded edge costs to graph decompositions

Label the vertices injectively by natural numbers. A good multiset of labelled
edges then describes either a one-edge subgraph or the subgraph traced by a
simple closed walk. The multiset sum in `Cost` certifies both coverage and
uniqueness at each ambient edge.
-/

namespace EG

open SimpleGraph Filter Asymptotics

universe u

section Bridge

variable {V : Type u} [Fintype V]

open scoped Classical in
private noncomputable def labelledEdges (lab : V ↪ ℕ) (G : SimpleGraph V) : Edges :=
  G.edgeFinset.map lab.sym2Map

/-- Lift both ends of an encoded edge, in the order specified by `x, y`. -/
private theorem lift_edge (lab : V ↪ ℕ) (G : SimpleGraph V) {x y : ℕ}
    (h : s(x,y) ∈ labelledEdges lab G) :
    ∃ u v : V, lab u = x ∧ lab v = y ∧ G.Adj u v := by
  classical
  obtain ⟨e, he, heq⟩ := Finset.mem_map.mp h
  induction e using Sym2.ind with
  | h a b =>
    have hab : G.Adj a b := mem_edgeFinset.mp he
    rcases Sym2.eq_iff.mp (show s(lab a, lab b) = s(x,y) from heq) with h | h
    · exact ⟨a, b, h.1, h.2, hab⟩
    · exact ⟨b, a, h.2, h.1, hab.symm⟩

/-- Read the chain between two labelled endpoints as an actual walk. Keep
both its vertex list and its edge list in order. -/
private theorem lift_chain (lab : V ↪ ℕ) (G : SimpleGraph V) (u v : V) (t : List ℕ)
    (h : ∀ e ∈ chainEdges (lab u :: (t ++ [lab v])), e ∈ labelledEdges lab G) :
    ∃ p : G.Walk u v, p.support.map lab = lab u :: (t ++ [lab v]) ∧
      p.edges.map lab.sym2Map = chainEdges (lab u :: (t ++ [lab v])) := by
  classical
  induction t generalizing u with
  | nil =>
    have hm := h s(lab u, lab v) (List.mem_cons_self ..)
    have huv : s(u,v) ∈ G.edgeFinset := (Finset.mem_map' lab.sym2Map).mp hm
    have ha : G.Adj u v := mem_edgeFinset.mp huv
    exact ⟨ha.toWalk, rfl, rfl⟩
  | cons b t ih =>
    have hm := h s(lab u, b) (List.mem_cons_self ..)
    obtain ⟨u', w, hu, rfl, hadj⟩ := lift_edge lab G hm
    obtain rfl := lab.injective hu
    obtain ⟨p, hs, he⟩ := ih w (fun e hmem => h e (List.mem_cons_of_mem _ hmem))
    refine ⟨p.cons hadj, ?_, ?_⟩
    · simp only [Walk.support_cons, List.map_cons, hs, List.cons_append]
    · change s(lab u', lab w) :: p.edges.map lab.sym2Map = _
      rw [he]; rfl

omit [Fintype V] in
private theorem isCycle_of_word (lab : V ↪ ℕ) {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (t : List ℕ) (hs : p.support.map lab = lab u :: (t ++ [lab u]))
    (hn : (lab u :: t).Nodup) (hl : 3 ≤ (lab u :: t).length) : p.IsCycle := by
  have hlen := congrArg List.length hs
  simp only [List.length_map, Walk.length_support, List.length_cons, List.length_append,
    List.length_nil] at hlen hl
  have h3 : 3 ≤ p.length := by omega
  refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, h3⟩
  rw [p.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega))]
  apply List.Nodup.of_map lab
  rw [List.map_tail, hs, List.tail_cons]
  exact List.nodup_append_comm.mpr hn

open scoped Classical in
private abbrev Piece {U : Type u} [Fintype U] (H : SimpleGraph U) : Prop :=
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

open scoped Classical in
/-- The vertices of `p.toSubgraph` are just the support of the walk: there
are no extraneous isolated vertices in the cycle piece. -/
private theorem cycle_piece {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    Piece p.toSubgraph.coe := by
  left
  refine ⟨Subgraph.connected_iff'.mp p.toSubgraph_connected, ?_⟩
  intro w
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp w.property)

omit [Fintype V] in
private theorem coe_edge_card {G : SimpleGraph V} (H : G.Subgraph) [Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  calc
    H.coe.edgeFinset.card = H.coe.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
    _ = (Sym2.map ((↑) : H.verts → V) '' H.coe.edgeSet).ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    _ = H.edgeSet.ncard := congrArg Set.ncard H.image_coe_edgeSet_coe

open scoped Classical in
/-- Realize one good part; the edge membership equivalence is in the original
ambient vertex type, not in the subtype of vertices of the chosen subgraph. -/
private theorem realize_piece (lab : V ↪ ℕ) (G : SimpleGraph V) {P : Multiset Edge}
    (hP : Good P) (h : ∀ e ∈ P, e ∈ labelledEdges lab G) :
    ∃ H : G.Subgraph, Piece H.coe ∧ ∀ e : Sym2 V, e ∈ H.edgeSet ↔ lab.sym2Map e ∈ P := by
  rcases hP with ⟨j, rfl⟩ | ⟨l, hn, hl, rfl⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp (h j (Multiset.mem_singleton_self _))
    induction e using Sym2.ind with
    | h a b =>
      have hab : G.Adj a b := mem_edgeFinset.mp he
      refine ⟨G.subgraphOfAdj hab, Or.inr ?_, ?_⟩
      · rw [coe_edge_card, edgeSet_subgraphOfAdj, Set.ncard_singleton]
      · intro e
        simp only [edgeSet_subgraphOfAdj, Set.mem_singleton_iff, Multiset.mem_singleton,
          lab.sym2Map.injective.eq_iff]
  · match l with
    | [] | [_] => simp at hl
    | x :: y :: t =>
      have hm : s(x,y) ∈ labelledEdges lab G := h _ (List.mem_cons_self ..)
      obtain ⟨u, _, rfl, _, _⟩ := lift_edge lab G hm
      obtain ⟨p, hs, he⟩ := lift_chain lab G u u (y :: t) (fun e hmem => h e hmem)
      have hp := isCycle_of_word lab p (y :: t) hs hn hl
      refine ⟨p.toSubgraph, cycle_piece hp, ?_⟩
      intro e
      change e ∈ p.toSubgraph.edgeSet ↔
        lab.sym2Map e ∈ chainEdges (lab u :: ((y :: t) ++ [lab u]))
      rw [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet, ← he,
        List.mem_map_of_injective lab.sym2Map.injective]

/-- If the total sum is nodup, two parts containing the same edge coincide. -/
private theorem parts_eq_of_mem {ps : Multiset (Multiset Edge)} (hn : ps.join.Nodup)
    {p q : Multiset Edge} (hp : p ∈ ps) (hq : q ∈ ps) {e : Edge} (hep : e ∈ p) (heq : e ∈ q) :
    p = q := by
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hp
  rcases Multiset.mem_cons.mp hq with h | h
  · exact h.symm
  · rw [Multiset.join_cons] at hn
    exact (Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hn) hep
      (Multiset.mem_join.mpr ⟨q, h, heq⟩)).elim

open scoped Classical in
/-- An exact cost witness on the labelled edges gives a decomposition of the
original graph with at most the same number of pieces. -/
private theorem decompose_labelled (lab : V ↪ ℕ) (G : SimpleGraph V) {k : ℕ}
    (hc : Cost (labelledEdges lab G).val k) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, Piece H.coe) ∧ IsDecomposition G D ∧ D.card ≤ k := by
  obtain ⟨ps, hp, hs, hk⟩ := hc
  have hsum : ps.join = (labelledEdges lab G).val := hs
  have hnod : ps.join.Nodup := hsum.symm ▸ (labelledEdges lab G).nodup
  have hmem (p : ps.toFinset) : p.val ∈ ps := Multiset.mem_toFinset.mp p.property
  have hsub (p : ps.toFinset) (e : Edge) (he : e ∈ p.val) : e ∈ labelledEdges lab G := by
    change e ∈ (labelledEdges lab G).val
    rw [← hsum]
    exact Multiset.mem_join.mpr ⟨_, hmem p, he⟩
  choose part hpart hedge using fun p : ps.toFinset => realize_piece lab G (hp _ (hmem p)) (hsub p)
  let D := Finset.univ.image part
  have inD (p : ps.toFinset) : part p ∈ D := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hH
    exact hpart p
  · apply Set.pairwiseDisjoint_iff.mpr
    rintro H hH K hK ⟨e, heH, heK⟩
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hK
    apply congrArg part
    exact Subtype.ext (parts_eq_of_mem hnod (hmem p) (hmem q)
      ((hedge p e).mp heH) ((hedge q e).mp heK))
  · ext e
    constructor
    · intro he
      obtain ⟨H, -, heH⟩ := Set.mem_iUnion₂.mp he
      exact H.edgeSet_subset heH
    · intro he
      have hm : lab.sym2Map e ∈ (labelledEdges lab G).val :=
        Finset.mem_map_of_mem _ (mem_edgeFinset.mpr he)
      rw [← hsum] at hm
      obtain ⟨p, hp, hep⟩ := Multiset.mem_join.mp hm
      let q : ps.toFinset := ⟨p, Multiset.mem_toFinset.mpr hp⟩
      exact Set.mem_iUnion₂_of_mem (inD q) ((hedge q e).mpr hep)
  · calc
      D.card ≤ (Finset.univ : Finset ps.toFinset).card := Finset.card_image_le
      _ = ps.toFinset.card := by simp
      _ ≤ ps.card := ps.toFinset_card_le
      _ ≤ k := hk

end Bridge

open scoped Classical in
/-- A uniform linear cost bound for valid graphs on natural-number labels
implies the graph decomposition statement in every vertex universe. The
`delta%` expands the piece predicate after its finite-type instances have
been elaborated for a general graph. -/
theorem spec_of_cost (h : ∃ C : ℕ, ∀ V E, Valid V E → Cost E.val (C * V.card)) :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, delta% Piece H.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨fun n => (C : ℝ) * (n : ℝ), isBigO_const_mul_self _ _ _, ?_⟩
  intro V _ _ G
  let lab : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  let S := Finset.univ.map lab
  have memS (v : V) : lab v ∈ S := Finset.mem_map_of_mem lab (Finset.mem_univ v)
  have hv : Valid S (labelledEdges lab G) := by
    intro x y he
    obtain ⟨u, v, rfl, rfl, huv⟩ := lift_edge lab G he
    exact ⟨memS u, memS v, fun hxy => huv.ne (lab.injective hxy)⟩
  obtain ⟨D, hparts, hdec, hk⟩ := decompose_labelled lab G (hC S _ hv)
  have hcard : S.card = Fintype.card V := by simp [S]
  rw [hcard] at hk
  refine ⟨D, hparts, hdec, ?_⟩
  change (D.card : ℝ) ≤ (C : ℝ) * (Fintype.card V : ℝ)
  exact_mod_cast hk

end EG
