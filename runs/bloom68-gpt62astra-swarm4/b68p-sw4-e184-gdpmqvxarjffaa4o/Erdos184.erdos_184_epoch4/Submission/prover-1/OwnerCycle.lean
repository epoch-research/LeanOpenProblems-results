import FormalConjecturesUtil

/-!
# A whole-packet cycle through owners

`OwnerPath` retains a simple client path and both assigned spokes in the ambient
simple graph. Disjointness is required only of the clients, not of the owners.
The cycle is returned together with the indices of the whole blocks it uses.
-/

namespace EGApprox
open SimpleGraph Finset

variable {V ι : Type*} {G : SimpleGraph V}

/-- A nontrivial client path with a spoke at each end. The two owners may coincide. -/
structure OwnerPath (G : SimpleGraph V) where
  first : V
  last : V
  leftOwner : V
  rightOwner : V
  path : G.Walk first last
  isPath : path.IsPath
  nontrivial : first ≠ last
  leftSpoke : G.Adj leftOwner first
  rightSpoke : G.Adj last rightOwner

namespace OwnerPath

/-- The walk from owner to owner, including the two spokes. -/
def walk (P : OwnerPath G) : G.Walk P.leftOwner P.rightOwner :=
  .cons P.leftSpoke (P.path.concat P.rightSpoke)

variable [DecidableEq V]

/-- Vertices of the client path, including its two ends. -/
def clients (P : OwnerPath G) : Finset V := P.path.support.toFinset

/-- All the edges of the augmented path, including both spokes. -/
def edges (P : OwnerPath G) : Finset (Sym2 V) := P.walk.edges.toFinset

/-- Both owners belong to the pool, which is disjoint from the entire client path. -/
def OwnedBy (P : OwnerPath G) (Z : Finset V) : Prop :=
  P.leftOwner ∈ Z ∧ P.rightOwner ∈ Z ∧ Disjoint P.clients Z

variable (P : OwnerPath G) {Z : Finset V}

@[simp] theorem mem_clients {x : V} : x ∈ P.clients ↔ x ∈ P.path.support :=
  List.mem_toFinset

/-- The edge block is literally the two spoke insertions into the client edge set. -/
theorem edges_eq : P.edges = insert s(P.leftOwner, P.first)
    (insert s(P.last, P.rightOwner) P.path.edges.toFinset) := by
  ext e
  simp [edges, walk, Walk.edges_concat, List.concat_eq_append, or_left_comm]

theorem edges_subset_edgeSet : (↑P.edges : Set (Sym2 V)) ⊆ G.edgeSet :=
  fun _ he ↦ P.walk.edges_subset_edgeSet (List.mem_toFinset.mp he)

/-- Finite-edge-set version for the downstream packing API. -/
theorem edges_subset_edgeFinset [Fintype G.edgeSet] : P.edges ⊆ G.edgeFinset :=
  fun _ he ↦ mem_edgeFinset.mpr (P.edges_subset_edgeSet he)

/-- Every edge of a block has a client endpoint, including either spoke. -/
theorem exists_client_mem_edge {e : Sym2 V} (he : e ∈ P.edges) :
    ∃ x ∈ P.clients, x ∈ e := by
  rw [P.edges_eq] at he
  rcases mem_insert.mp he with rfl | he
  · exact ⟨P.first, by simp, Sym2.mem_mk_right ..⟩
  rcases mem_insert.mp he with rfl | he
  · exact ⟨P.last, by simp, Sym2.mem_mk_left ..⟩
  obtain ⟨a, b⟩ := e
  exact ⟨a, P.mem_clients.mpr (P.path.fst_mem_support_of_mem_edges (List.mem_toFinset.mp he)),
    Sym2.mem_mk_left ..⟩

/-- A vertex of an edge is either a client of that block or an owner. -/
theorem client_or_owner_of_mem_edge (h : P.OwnedBy Z) {e : Sym2 V} (he : e ∈ P.edges)
    {x : V} (hx : x ∈ e) : x ∈ P.clients ∨ x ∈ Z := by
  have hs := Walk.mem_support_of_mem_edges (p := P.walk) (List.mem_toFinset.mp he) hx
  simp only [walk, Walk.support_cons, Walk.support_concat, List.mem_cons,
    List.mem_append, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | hc | rfl
  · exact Or.inr h.1
  · exact Or.inl (P.mem_clients.mpr hc)
  · exact Or.inr h.2.1

private theorem owner_notMem (h : P.OwnedBy Z) :
    P.leftOwner ∉ P.path.support ∧ P.rightOwner ∉ P.path.support :=
  ⟨fun hl ↦ disjoint_left.mp h.2.2 (P.mem_clients.mpr hl) h.1,
   fun hr ↦ disjoint_left.mp h.2.2 (P.mem_clients.mpr hr) h.2.1⟩

private theorem concat_isPath (h : P.OwnedBy Z) : (P.path.concat P.rightSpoke).IsPath := by
  rw [Walk.isPath_def, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
  exact ⟨(P.owner_notMem h).2, P.isPath.support_nodup⟩

theorem walk_isTrail (h : P.OwnedBy Z) : P.walk.IsTrail := by
  apply (P.concat_isPath h).isTrail.cons
  simp only [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton,
    not_or, Sym2.eq_iff, not_and]
  refine ⟨fun he ↦ (P.owner_notMem h).1 (P.path.fst_mem_support_of_mem_edges he), ?_⟩
  exact ⟨fun hl _ ↦ (P.owner_notMem h).1 (by rw [hl]; exact P.path.end_mem_support), fun _ ↦ P.nontrivial⟩

theorem card_edges (h : P.OwnedBy Z) : P.edges.card = P.clients.card + 1 := by
  rw [edges, clients, List.toFinset_card_of_nodup (P.walk_isTrail h).edges_nodup,
    List.toFinset_card_of_nodup P.isPath.support_nodup, Walk.length_edges, Walk.length_support]
  simp [walk, Walk.length_cons]

private theorem ncard_of_path_or_cycle {a b x : V} (w : G.Walk a b) (ht : w.IsTrail)
    (hn : ¬ w.Nil) (htail : w.support.tail.Nodup) (hp : a ≠ b → w.IsPath)
    (hx : x ∈ w.support) (ha : x ≠ a) (hb : x ≠ b) :
    (w.toSubgraph.neighborSet x).ncard = 2 := by
  by_cases heq : a = b
  · subst b
    have hc : w.IsCycle := ⟨⟨ht, fun he ↦ hn (Walk.eq_nil_iff_nil.mp he)⟩, htail⟩
    exact hc.ncard_neighborSet_toSubgraph_eq_two hx
  · obtain ⟨k, hk, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    rw [← hk]
    apply (hp heq).ncard_neighborSet_toSubgraph_internal_eq_two
    · rintro rfl
      exact ha (by simpa using hk.symm)
    · exact lt_of_le_of_ne hlen (fun he ↦ hb (hk ▸ w.getVert_of_length_le he.ge))

/-- At every client, the augmented walk has exactly two neighbors, even for a common owner. -/
theorem ncard_neighbors (h : P.OwnedBy Z) {x : V} (hx : x ∈ P.clients) :
    (P.walk.toSubgraph.neighborSet x).ncard = 2 := by
  have hx' := P.mem_clients.mp hx
  have hn := P.owner_notMem h
  apply ncard_of_path_or_cycle P.walk (P.walk_isTrail h) Walk.not_nil_cons
  · exact (P.concat_isPath h).support_nodup
  · intro hlr
    exact (P.concat_isPath h).cons (by simp [hn.1, hlr])
  · simp [walk, hx']
  · exact fun he ↦ hn.1 (he ▸ hx')
  · exact fun he ↦ hn.2 (he ▸ hx')

end OwnerPath

variable [DecidableEq V]

/-- If at least `T.card` allowed edges lie on the nonempty carrier `T`, there is a cycle
using only allowed edges. Isolated ambient vertices do not count. -/
theorem exists_cycle_of_edges_ge_vertices (S : Finset (Sym2 V)) (T : Finset V)
    (hG : (S : Set (Sym2 V)) ⊆ G.edgeSet) (hT : T.Nonempty)
    (hvert : ∀ e ∈ S, ∀ x ∈ e, x ∈ T) (hc : T.card ≤ S.card) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.edges.toFinset ⊆ S := by
  classical
  let K : G.Subgraph := {
    verts := ↑T
    Adj := fun x y ↦ s(x,y) ∈ S
    adj_sub := fun he ↦ G.mem_edgeSet.mp (hG he)
    edge_vert := fun {x y} he ↦ hvert s(x,y) he x (Sym2.mem_mk_left ..)
    symm.symm := fun x y he ↦ by simpa only [Sym2.eq_swap (a := y) (b := x)] using he }
  have hE : K.edgeSet = (S : Set (Sym2 V)) := by ext ⟨a,b⟩; rfl
  let : Fintype K.verts := inferInstanceAs (Fintype ↥T)
  let : Nonempty K.verts := hT.to_subtype
  have himg := K.image_coe_edgeSet_coe.trans hE
  have hcard : S.card ≤ K.coe.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, ← himg]
    exact Set.ncard_image_le
  have hacyc : ¬ K.coe.IsAcyclic := by
    intro h
    obtain ⟨F, hKF, _, htree⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic
      (le_top (a := K.coe)) h
    have hlt : K.coe.edgeFinset.card < Fintype.card K.verts :=
      (card_le_card (edgeFinset_mono hKF)).trans_lt (by have := htree.card_edgeFinset; omega)
    have ht : Fintype.card K.verts = T.card := Fintype.card_coe T
    rw [ht, edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] at hlt
    exact (hc.trans hcard).not_gt hlt
  unfold IsAcyclic at hacyc
  push Not at hacyc
  obtain ⟨v, c, hcycle⟩ := hacyc
  refine ⟨v, c.map K.hom, hcycle.map K.hom_injective, ?_⟩
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp (c.edges_map K.hom ▸ List.mem_toFinset.mp he)
  exact (show Sym2.map Subtype.val e' ∈ (S : Set (Sym2 V)) from
    himg ▸ Set.mem_image_of_mem _ (c.edges_subset_edgeSet he'))

omit [DecidableEq V] in
private theorem along_owner_walk {a b : V} (p : G.Walk a b)
    {Q : V → Prop} (hs : ∀ {x y : V}, s(x,y) ∈ p.edges → (Q x ↔ Q y)) :
    ∀ z ∈ p.support, Q a ↔ Q z := by
  induction p with
  | nil => simp
  | @cons x y b hadj p ih =>
    have hxy : Q x ↔ Q y := hs (by simp)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · exact hxy.trans (ih (fun he ↦ hs (List.mem_cons_of_mem _ he)) z hz)

section Blocks
variable {I : Finset ι} {Z : Finset V} {P : ι → OwnerPath G}
  (ho : ∀ i ∈ I, (P i).OwnedBy Z)
  (hd : (I : Set ι).Pairwise (fun i j ↦ Disjoint (P i).clients (P j).clients))

include ho hd

private theorem index_eq_of_client_on_edge {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    {x : V} (hx : x ∈ (P i).clients) {e : Sym2 V} (he : e ∈ (P j).edges) (hxe : x ∈ e) : i = j := by
  by_contra hij
  rcases (P j).client_or_owner_of_mem_edge (ho j hj) he hxe with hxj | hxZ
  · exact disjoint_left.mp (hd hi hj hij) hx hxj
  · exact disjoint_left.mp (ho i hi).2.2 hx hxZ

/-- With disjoint clients, the augmented blocks are edge-disjoint, spokes included. -/
theorem ownerPath_edges_pairwise : (I : Set ι).PairwiseDisjoint (fun i ↦ (P i).edges) := by
  intro i hi j hj hij
  refine disjoint_left.mpr fun e hei hej ↦ ?_
  obtain ⟨x, hx, hxe⟩ := (P i).exists_client_mem_edge hei
  exact hij (index_eq_of_client_on_edge ho hd hi hj hx hej hxe)

/-- In a cycle contained in the active union, meeting even one edge of a block forces
all its edges, not just its internal client edges. -/
theorem ownerPath_edges_subset_of_cycle_hits {v : V} {c : G.Walk v v} (hcycle : c.IsCycle)
    (hu : c.edges.toFinset ⊆ I.biUnion (fun i ↦ (P i).edges)) {i : ι} (hi : i ∈ I)
    (hhit : ∃ e ∈ (P i).edges, e ∈ c.edges) : (P i).edges ⊆ c.edges.toFinset := by
  -- At a visited client of i the cycle's neighbor set is contained in i's, and both have size two.
  have force {x y : V} (hx : x ∈ (P i).clients) (hxc : x ∈ c.support)
      (hxy : s(x,y) ∈ (P i).edges) : s(x,y) ∈ c.edges := by
    have hsub : c.toSubgraph.neighborSet x ⊆ (P i).walk.toSubgraph.neighborSet x := by
      intro z hz
      have he := List.mem_toFinset.mpr (Walk.adj_toSubgraph_iff_mem_edges.mp hz)
      obtain ⟨j, hj, hej⟩ := mem_biUnion.mp (hu he)
      have hij := index_eq_of_client_on_edge ho hd hi hj hx hej (Sym2.mem_mk_left ..)
      subst j
      exact Walk.adj_toSubgraph_iff_mem_edges.mpr (List.mem_toFinset.mp hej)
    have heq := Set.eq_of_subset_of_ncard_le hsub (by
      rw [(P i).ncard_neighbors (ho i hi) hx, hcycle.ncard_neighborSet_toSubgraph_eq_two hxc])
      (Walk.finite_neighborSet_toSubgraph _)
    apply Walk.adj_toSubgraph_iff_mem_edges.mp
    change y ∈ c.toSubgraph.neighborSet x
    rw [heq]
    exact Walk.adj_toSubgraph_iff_mem_edges.mpr (List.mem_toFinset.mp hxy)
  -- Thus cycle membership propagates along the entire client path, in either direction.
  have step {a b : V} (he : s(a,b) ∈ (P i).path.edges) (ha : a ∈ c.support) : b ∈ c.support := by
    apply c.snd_mem_support_of_mem_edges (t := a)
    apply force ((P i).mem_clients.mpr ((P i).path.fst_mem_support_of_mem_edges he)) ha
    rw [(P i).edges_eq]
    exact mem_insert_of_mem (mem_insert_of_mem (List.mem_toFinset.mpr he))
  have propagate := along_owner_walk (P i).path (Q := fun x ↦ x ∈ c.support)
    (fun {a b} he ↦ ⟨step he, step (by rwa [Sym2.eq_swap (a := b) (b := a)])⟩)
  obtain ⟨e, hei, hec⟩ := hhit
  obtain ⟨x, hx, hxe⟩ := (P i).exists_client_mem_edge hei
  have hf := (propagate x ((P i).mem_clients.mp hx)).mpr (Walk.mem_support_of_mem_edges hec hxe)
  intro f hfi
  obtain ⟨y, hy, hyf⟩ := (P i).exists_client_mem_edge hfi
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hyf
  exact List.mem_toFinset.mpr (force hy ((propagate y ((P i).mem_clients.mp hy)).mp hf) hfi)

/-- Closure in indexed form: any cycle in the active union is exactly a nonempty union
of active blocks. No cardinality hypothesis is needed for closure. -/
theorem ownerCycle_blocks {v : V} {c : G.Walk v v} (hcycle : c.IsCycle)
    (hu : c.edges.toFinset ⊆ I.biUnion (fun i ↦ (P i).edges)) :
    ∃ J ⊆ I, J.Nonempty ∧ c.edges.toFinset = J.biUnion (fun i ↦ (P i).edges) := by
  classical
  let J := I.filter fun i ↦ ∃ e ∈ (P i).edges, e ∈ c.edges
  have cover {e : Sym2 V} (he : e ∈ c.edges.toFinset) : e ∈ J.biUnion (fun i ↦ (P i).edges) := by
    obtain ⟨i, hi, hei⟩ := mem_biUnion.mp (hu he)
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi, e, hei, List.mem_toFinset.mp he⟩, hei⟩
  obtain ⟨e, he⟩ := c.edges.exists_mem_of_ne_nil (mt Walk.edges_eq_nil.mp hcycle.not_nil)
  obtain ⟨i, hi, _⟩ := mem_biUnion.mp (cover (List.mem_toFinset.mpr he))
  refine ⟨J, filter_subset _ _, ⟨i, hi⟩, Subset.antisymm (fun _ ↦ cover) ?_⟩
  intro f hf
  obtain ⟨j, hj, hfj⟩ := mem_biUnion.mp hf
  obtain ⟨hj, hhit⟩ := mem_filter.mp hj
  exact ownerPath_edges_subset_of_cycle_hits ho hd hcycle hu hj hhit hfj

end Blocks

/-- The owner-cycle lemma, including equality. The nonempty hypothesis is necessary only
because the numerical condition also holds when `I = Z = ∅`. Neither the ambient type nor
the index type needs to be finite. -/
theorem exists_ownerCycle (I : Finset ι) (Z : Finset V) (P : ι → OwnerPath G)
    (ho : ∀ i ∈ I, (P i).OwnedBy Z)
    (hd : (I : Set ι).Pairwise (fun i j ↦ Disjoint (P i).clients (P j).clients))
    (hI : I.Nonempty) (hc : Z.card ≤ I.card) :
    ∃ J ⊆ I, J.Nonempty ∧ ∃ (v : V) (c : G.Walk v v),
      c.IsCycle ∧ c.edges.toFinset = J.biUnion (fun i ↦ (P i).edges) := by
  let T := Z ∪ I.biUnion (fun i ↦ (P i).clients)
  let S := I.biUnion (fun i ↦ (P i).edges)
  have hsize : T.card ≤ S.card := calc
    T.card ≤ Z.card + (I.biUnion (fun i ↦ (P i).clients)).card := card_union_le ..
    _ ≤ I.card + ∑ i ∈ I, (P i).clients.card := Nat.add_le_add hc card_biUnion_le
    _ = ∑ i ∈ I, ((P i).clients.card + 1) := by simp [sum_add_distrib, add_comm]
    _ = ∑ i ∈ I, (P i).edges.card := sum_congr rfl (fun i hi ↦ ((P i).card_edges (ho i hi)).symm)
    _ = S.card := (card_biUnion (ownerPath_edges_pairwise ho hd)).symm
  obtain ⟨i, hi⟩ := hI
  have hT : T.Nonempty := ⟨(P i).leftOwner, mem_union_left _ (ho i hi).1⟩
  have hG : (S : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    obtain ⟨j, _, hej⟩ := mem_biUnion.mp he
    exact (P j).edges_subset_edgeSet hej
  have hvert : ∀ e ∈ S, ∀ x ∈ e, x ∈ T := by
    intro e he x hx
    obtain ⟨j, hj, hej⟩ := mem_biUnion.mp he
    rcases (P j).client_or_owner_of_mem_edge (ho j hj) hej hx with h | h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j, hj, h⟩)
    · exact mem_union_left _ h
  obtain ⟨v, c, hcycle, hu⟩ := exists_cycle_of_edges_ge_vertices S T hG hT hvert hsize
  obtain ⟨J, hJI, hJ, heq⟩ := ownerCycle_blocks ho hd hcycle hu
  exact ⟨J, hJI, hJ, v, c, hcycle, heq⟩

/-- Strict-threshold form for a pass with more active packets than owners. -/
theorem exists_ownerCycle_of_lt (I : Finset ι) (Z : Finset V) (P : ι → OwnerPath G)
    (ho : ∀ i ∈ I, (P i).OwnedBy Z)
    (hd : (I : Set ι).Pairwise (fun i j ↦ Disjoint (P i).clients (P j).clients))
    (hc : Z.card < I.card) :
    ∃ J ⊆ I, J.Nonempty ∧ ∃ (v : V) (c : G.Walk v v),
      c.IsCycle ∧ c.edges.toFinset = J.biUnion (fun i ↦ (P i).edges) :=
  exists_ownerCycle I Z P ho hd (card_pos.mp (Nat.zero_le _ |>.trans_lt hc)) hc.le

end EGApprox
