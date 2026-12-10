import Submission.EG184.Defs

/-!
# The cycle-or-single-edge partition cost

The cost API works with arbitrary edge multisets, not only those coming from simple graphs.
In particular, `EG184.cost_add_le` needs no disjointness hypothesis.

* `EG184.allowed_decomposition_of_q_le` uses the same predicate as the specification, without
  importing it. `EG184.decomposition_of_q_le` gives the unfolded condition.
* `EG184.edgeFinset_shores` gives an exact partition after lifting the child edges.
  `EG184.exists_shore_children` packages the resulting cost bound and exact vertex orders.
-/

open SimpleGraph

namespace EG184

variable {V W : Type*}

/-- The minimum in `cost` is attained. -/
theorem cost_bound (s : Multiset (Sym2 V)) : Bound s (cost s) := by
  classical
  exact Nat.find_spec _

/-- Any certificate is an upper bound for the minimum. -/
theorem cost_le {s : Multiset (Sym2 V)} {k : ℕ} (h : Bound s k) : cost s ≤ k := by
  classical
  exact Nat.find_min' _ h

theorem Bound.mono {s : Multiset (Sym2 V)} {k l : ℕ} (h : Bound s k) (hkl : k ≤ l) :
    Bound s l := by
  obtain ⟨d, hd, he, hc⟩ := h
  exact ⟨d, hd, he, hc.trans hkl⟩

theorem bound_iff_cost_le {s : Multiset (Sym2 V)} {k : ℕ} : Bound s k ↔ cost s ≤ k :=
  ⟨cost_le, (cost_bound s).mono⟩

theorem cost_le_card (s : Multiset (Sym2 V)) : cost s ≤ s.card := cost_le (bound_card s)

theorem Bound.add {s t : Multiset (Sym2 V)} {k l : ℕ} (hs : Bound s k) (ht : Bound t l) :
    Bound (s + t) (k + l) := by
  obtain ⟨d, hd, rfl, hk⟩ := hs
  obtain ⟨c, hc, rfl, hl⟩ := ht
  refine ⟨d + c, fun b h ↦ (Multiset.mem_add.mp h).elim (hd b) (hc b),
    Multiset.join_add .., ?_⟩
  simpa only [Multiset.card_add] using Nat.add_le_add hk hl

theorem cost_add_le (s t : Multiset (Sym2 V)) : cost (s + t) ≤ cost s + cost t :=
  cost_le ((cost_bound s).add (cost_bound t))

theorem block_singleton (e : Sym2 V) : Block ({e} : Multiset _) := Or.inl ⟨e, rfl⟩

theorem cost_block_le_one {s : Multiset (Sym2 V)} (hs : Block s) : cost s ≤ 1 := by
  apply cost_le
  exact ⟨{s}, by simpa using hs, Multiset.singleton_join _, by simp⟩

/-- A cycle in any ambient graph gives a `Block`, by viewing its walk in the complete graph. -/
theorem block_of_isCycle {G : SimpleGraph V} {x : V} {p : G.Walk x x} (hp : p.IsCycle) :
    Block (p.edges : Multiset (Sym2 V)) := by
  refine Or.inr ⟨x, p.mapLe le_top, hp.mapLe le_top, ?_⟩
  rw [Walk.edges_mapLe_eq_edges]

theorem cost_cycle_le_one {G : SimpleGraph V} {x : V} {p : G.Walk x x} (hp : p.IsCycle) :
    cost (p.edges : Multiset (Sym2 V)) ≤ 1 := cost_block_le_one (block_of_isCycle hp)

/-- Relabel a block by mapping the witnessing complete-graph walk along an embedding. -/
theorem Block.map {s : Multiset (Sym2 V)} (hs : Block s) (f : V → W)
    (hf : Function.Injective f) : Block (s.map (Sym2.map f)) := by
  rcases hs with ⟨e, rfl⟩ | ⟨x, p, hp, rfl⟩
  · simpa using block_singleton (Sym2.map f e)
  · let g : (⊤ : SimpleGraph V) →g (⊤ : SimpleGraph W) :=
      (Embedding.completeGraph (⟨f, hf⟩ : V ↪ W)).toHom
    refine Or.inr ⟨g x, p.map g, (Walk.isCycle_map_iff_of_injective (f := g) hf).2 hp, ?_⟩
    rw [Walk.edges_map]
    rfl

theorem Bound.map {s : Multiset (Sym2 V)} {k : ℕ} (hs : Bound s k) (f : V → W)
    (hf : Function.Injective f) : Bound (s.map (Sym2.map f)) k := by
  obtain ⟨d, hd, rfl, hc⟩ := hs
  refine ⟨d.map (Multiset.map (Sym2.map f)), ?_, (Multiset.map_join ..).symm, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    exact (hd a ha).map f hf
  · simpa only [Multiset.card_map] using hc

theorem cost_map_le (f : V → W) (hf : Function.Injective f) (s : Multiset (Sym2 V)) :
    cost (s.map (Sym2.map f)) ≤ cost s := cost_le ((cost_bound s).map f hf)

/- Realizing a minimum partition by subgraphs. -/

/-- The allowed pieces, definitionally the predicate of the target specification. -/
def Allowed {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open Classical in
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

/-- Unfold `Allowed` even if the edge set or neighbor sets carry different `Fintype` instances. -/
theorem allowed_iff {U : Type*} [Fintype U] (H : SimpleGraph U)
    [H.LocallyFinite] [Fintype H.edgeSet] :
    Allowed H ↔ (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1 := by
  simp only [Allowed, IsRegularOfDegree, ← card_neighborSet_eq_degree, edgeFinset_card,
    Set.fintypeCard_eq_ncard]

private theorem coe_edge_card {G : SimpleGraph V} (H : G.Subgraph) [Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard, ← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

open Classical in
/-- A block supported on the edges of `G` can be realized *in* `G`, with exactly those edges. -/
theorem Block.exists_subgraph [Fintype V] {G : SimpleGraph V} {b : Multiset (Sym2 V)}
    (hb : Block b) (hG : ∀ e ∈ b, e ∈ G.edgeSet) :
    ∃ H : G.Subgraph, Allowed H.coe ∧ ∀ e, e ∈ H.edgeSet ↔ e ∈ b := by
  rcases hb with ⟨e, rfl⟩ | ⟨x, p, hp, rfl⟩
  · induction e using Sym2.ind with
    | h v w =>
      have he : G.Adj v w := hG s(v,w) (by simp)
      refine ⟨G.subgraphOfAdj he, Or.inr ?_, ?_⟩
      · rw [coe_edge_card, edgeSet_subgraphOfAdj, Set.ncard_singleton]
      · simp [edgeSet_subgraphOfAdj]
  · have hm : ∀ e ∈ p.edges, e ∈ G.edgeSet := fun e he ↦ hG e he
    let w := p.transfer G hm
    have hw : w.IsCycle := hp.transfer hm
    refine ⟨w.toSubgraph, Or.inl ⟨w.toSubgraph_connected.coe, ?_⟩, ?_⟩
    · intro z
      rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
      exact hw.ncard_neighborSet_toSubgraph_eq_two (w.mem_verts_toSubgraph.mp z.property)
    · intro e
      simpa only [w, Walk.edges_transfer, Multiset.mem_coe] using (w.mem_edges_toSubgraph (e := e))

/-- Different summands in a duplicate-free join cannot share an element. -/
private theorem disjoint_of_nodup_join {α : Type*} {d : Multiset (Multiset α)} {a b : Multiset α}
    (hd : d.join.Nodup) (ha : a ∈ d) (hb : b ∈ d) (hne : a ≠ b) : Disjoint a b := by
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hbr := (Multiset.mem_cons.mp hb).resolve_left hne.symm
  rw [Multiset.join_cons] at hd
  apply Multiset.disjoint_left.mpr
  intro e ea eb
  exact Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hd) ea
    (Multiset.mem_join.mpr ⟨b, hbr, eb⟩)

open Classical in
/-- Realize all blocks of an edge partition. The join equation supplies both the union and
pairwise edge-disjointness, since `G.edgeFinset.val` is duplicate-free. -/
theorem decomposition_of_bound [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] {k : ℕ}
    (h : Bound G.edgeFinset.val k) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, Allowed H.coe) ∧ IsDecomposition G D ∧ D.card ≤ k := by
  obtain ⟨d, hd, he, hc⟩ := h
  have ex (b : {b // b ∈ d}) :
      ∃ H : G.Subgraph, Allowed H.coe ∧ ∀ e, e ∈ H.edgeSet ↔ e ∈ b.val := by
    apply (hd _ b.property).exists_subgraph
    intro e heb
    have hj : e ∈ d.join := Multiset.mem_join.mpr ⟨b.val, b.property, heb⟩
    rw [he] at hj
    exact mem_edgeFinset.mp hj
  choose H hH hmem using ex
  let D := (d.attach.map H).toFinset
  have hD {K : G.Subgraph} : K ∈ D ↔ ∃ b, H b = K := by simp [D]
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro K hK
    obtain ⟨b, rfl⟩ := hD.mp hK
    exact hH b
  · intro K hK J hJ hne
    obtain ⟨b, rfl⟩ := hD.mp hK
    obtain ⟨c, rfl⟩ := hD.mp hJ
    have hbc : b.val ≠ c.val := fun h ↦ hne (congrArg H (Subtype.ext h))
    have hdj := disjoint_of_nodup_join (he.symm ▸ G.edgeFinset.nodup) b.property c.property hbc
    apply Set.disjoint_left.mpr
    intro e eb ec
    exact Multiset.disjoint_left.mp hdj ((hmem b e).mp eb) ((hmem c e).mp ec)
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨K, _, heK⟩
      exact K.edgeSet_subset heK
    · intro heG
      have hed : e ∈ d.join := he ▸ mem_edgeFinset.mpr heG
      obtain ⟨b, hb, heb⟩ := Multiset.mem_join.mp hed
      let i : {b // b ∈ d} := ⟨b, hb⟩
      exact ⟨H i, hD.mpr ⟨i, rfl⟩, (hmem i e).mpr heb⟩
  · calc D.card ≤ (d.attach.map H).card := Multiset.toFinset_card_le _
         _ = d.card := by rw [Multiset.card_map, Multiset.card_attach]
         _ ≤ k := hc

open Classical in
/-- A bound on `q` gives a decomposition with the specification's allowed-piece predicate. -/
theorem allowed_decomposition_of_q_le [Fintype V] (G : SimpleGraph V) {k : ℕ} (h : q G ≤ k) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, Allowed H.coe) ∧ IsDecomposition G D ∧ D.card ≤ k :=
  decomposition_of_bound G (bound_iff_cost_le.mpr h)

/-- The bridge with the piece predicate written out, for any instances computing degrees and
edge counts. They are available with `classical` on a finite vertex type. -/
theorem decomposition_of_q_le [Fintype V] (G : SimpleGraph V)
    [∀ H : G.Subgraph, H.coe.LocallyFinite] [∀ H : G.Subgraph, Fintype H.coe.edgeSet]
    {k : ℕ} (h : q G ≤ k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ k := by
  classical
  obtain ⟨D, ha, hd, hc⟩ := allowed_decomposition_of_q_le G h
  exact ⟨D, fun H hH ↦ (allowed_iff H.coe).mp (ha H hH), hd, hc⟩

/- Restricting to two possibly overlapping shores. -/

/-- Use whichever `Fintype` instance the caller has for the edge set. -/
theorem q_eq_cost_edgeFinset [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    q G = cost G.edgeFinset.val := by
  unfold q
  congr 3
  exact Subsingleton.elim _ _

/-- Lift two partitions to a common vertex type. The multiset equation specifies that every
parent edge occurs exactly once; the images of the *vertices* need not be disjoint. -/
theorem q_le_of_edgeFinset_sum {U : Type*} [Fintype V] [Fintype U] [Fintype W]
    (G : SimpleGraph V) (G₁ : SimpleGraph U) (G₂ : SimpleGraph W)
    [Fintype G.edgeSet] [Fintype G₁.edgeSet] [Fintype G₂.edgeSet]
    (f : U → V) (hf : Function.Injective f) (g : W → V) (hg : Function.Injective g)
    (he : G.edgeFinset.val = G₁.edgeFinset.val.map (Sym2.map f) +
      G₂.edgeFinset.val.map (Sym2.map g)) : q G ≤ q G₁ + q G₂ := by
  rw [q_eq_cost_edgeFinset G, q_eq_cost_edgeFinset G₁, q_eq_cost_edgeFinset G₂, he]
  exact (cost_add_le _ _).trans (Nat.add_le_add (cost_map_le f hf _) (cost_map_le g hg _))

/-- Left child: keep the full graph induced on `A`. -/
abbrev shoreLeft (G : SimpleGraph V) (A : Finset V) : SimpleGraph A := G.induce (A : Set V)

/-- Right child: induce on `B` *after* giving all edges internal to `A` to the left child. -/
abbrev shoreRight (G : SimpleGraph V) (A B : Finset V) : SimpleGraph B :=
  (G.deleteEdges (A.sym2 : Set (Sym2 V))).induce (B : Set V)

theorem shoreRight_le_induce (G : SimpleGraph V) (A B : Finset V) :
    shoreRight G A B ≤ G.induce (B : Set V) :=
  comap_monotone (Function.Embedding.subtype _) (G.deleteEdges_le _)

/-- Lift the induced edges from the finite subtype to an ambient multiset. -/
theorem edgeFinset_induce_lift [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V)
    [Fintype G.edgeSet] [Fintype (shoreLeft G A).edgeSet] :
    (shoreLeft G A).edgeFinset.val.map (Sym2.map (Subtype.val : A → V)) =
      (G.edgeFinset ∩ A.sym2).val := by
  classical
  change (Finset.map (Function.Embedding.subtype (· ∈ A)).sym2Map (shoreLeft G A).edgeFinset).val = _
  apply congrArg Finset.val
  have h := map_edgeFinset_induce (G := G) (s := (A : Set V))
  rw [Finset.toFinset_coe] at h
  convert! h using 3

/-- After lifting the right child's edges, the deleted edges are exactly those internal to `A`. -/
theorem edgeFinset_shoreRight_lift [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    [Fintype G.edgeSet] [Fintype (shoreRight G A B).edgeSet] :
    (shoreRight G A B).edgeFinset.val.map (Sym2.map (Subtype.val : B → V)) =
      ((G.edgeFinset \ A.sym2) ∩ B.sym2).val := by
  classical
  calc _ = ((G.deleteEdges (A.sym2 : Set _)).edgeFinset ∩ B.sym2).val :=
            edgeFinset_induce_lift _ _
       _ = _ := by rw [edgeFinset_deleteEdges]

/-- With no edge crossing between the exclusive shores, every edge has both ends on one shore. -/
theorem edge_mem_sym2_or_of_shores [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (hcover : A ∪ B = Finset.univ) (hsep : ∀ x ∈ A \ B, ∀ y ∈ B \ A, ¬ G.Adj x y) :
    ∀ e ∈ G.edgeSet, e ∈ A.sym2 ∨ e ∈ B.sym2 := by
  have cov (v : V) : v ∈ A ∨ v ∈ B := Finset.mem_union.mp (hcover ▸ Finset.mem_univ _)
  intro e
  induction e using Sym2.ind with
  | h u v =>
    intro he
    have huv : G.Adj u v := he
    simp only [Finset.mk_mem_sym2_iff]
    simp only [Finset.mem_sdiff] at hsep
    by_cases hu : u ∈ A
    · by_cases hv : v ∈ A
      · exact .inl ⟨hu, hv⟩
      · have hvB := (cov v).resolve_left hv
        exact .inr ⟨by_contra fun h ↦ hsep u ⟨hu, h⟩ v ⟨hvB, hv⟩ huv, hvB⟩
    · have huB := (cov u).resolve_left hu
      refine .inr ⟨huB, ?_⟩
      exact by_contra fun h ↦ hsep v ⟨(cov v).resolve_right h, h⟩ u ⟨huB, hu⟩ huv.symm

/-- Exact multiset edge partition for a separation. This holds even with an empty shore,
nonempty overlap, or isolated vertices. -/
theorem edgeFinset_shores [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    [Fintype G.edgeSet] [Fintype (shoreLeft G A).edgeSet] [Fintype (shoreRight G A B).edgeSet]
    (hcover : A ∪ B = Finset.univ) (hsep : ∀ x ∈ A \ B, ∀ y ∈ B \ A, ¬ G.Adj x y) :
    G.edgeFinset.val = (shoreLeft G A).edgeFinset.val.map (Sym2.map (Subtype.val : A → V)) +
      (shoreRight G A B).edgeFinset.val.map (Sym2.map (Subtype.val : B → V)) := by
  rw [edgeFinset_induce_lift, edgeFinset_shoreRight_lift]
  let L := G.edgeFinset ∩ A.sym2
  let R := (G.edgeFinset \ A.sym2) ∩ B.sym2
  have hd : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro e hl hr
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr).1).2 (Finset.mem_inter.mp hl).2
  have hun : G.edgeFinset = L.disjUnion R hd := by
    ext e
    simp only [L, R, Finset.mem_disjUnion, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro he
      by_cases ha : e ∈ A.sym2
      · exact .inl ⟨he, ha⟩
      · exact .inr ⟨⟨he, ha⟩, (edge_mem_sym2_or_of_shores G A B hcover hsep e
          (mem_edgeFinset.mp he)).resolve_left ha⟩
    · exact fun h ↦ h.elim And.left (fun hr ↦ hr.1.1)
  exact congrArg Finset.val hun

/-- The lift equality also conserves the total edge count exactly. -/
theorem card_edgeFinset_shores [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    [Fintype G.edgeSet] [Fintype (shoreLeft G A).edgeSet] [Fintype (shoreRight G A B).edgeSet]
    (hcover : A ∪ B = Finset.univ) (hsep : ∀ x ∈ A \ B, ∀ y ∈ B \ A, ¬ G.Adj x y) :
    G.edgeFinset.card = (shoreLeft G A).edgeFinset.card + (shoreRight G A B).edgeFinset.card := by
  simpa only [Multiset.card_add, Multiset.card_map, Finset.card_val] using
    congrArg Multiset.card (edgeFinset_shores G A B hcover hsep)

/-- Splitting at a separation costs at most the sum of the two child costs. -/
theorem q_le_shores [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (hcover : A ∪ B = Finset.univ) (hsep : ∀ x ∈ A \ B, ∀ y ∈ B \ A, ¬ G.Adj x y) :
    q G ≤ q (shoreLeft G A) + q (shoreRight G A B) := by
  classical
  exact q_le_of_edgeFinset_sum G _ _ Subtype.val Subtype.val_injective Subtype.val
    Subtype.val_injective (edgeFinset_shores G A B hcover hsep)

/-- The only duplicated vertices in the two child orders are the vertices of the separator. -/
theorem card_shores [Fintype V] [DecidableEq V] (A B : Finset V) (hcover : A ∪ B = Finset.univ) :
    Fintype.card A + Fintype.card B = Fintype.card V + (A ∩ B).card := by
  rw [Fintype.card_coe, Fintype.card_coe, ← Finset.card_union_add_card_inter A B, hcover,
    Finset.card_univ]

/-- Binary-separation API: both children are subgraphs of their respective induced graphs,
their costs suffice, and their vertex orders are exact (including isolates). -/
theorem exists_shore_children [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (hcover : A ∪ B = Finset.univ) (hsep : ∀ x ∈ A \ B, ∀ y ∈ B \ A, ¬ G.Adj x y) :
    ∃ (G₁ : SimpleGraph A) (G₂ : SimpleGraph B),
      G₁ ≤ G.induce (A : Set V) ∧ G₂ ≤ G.induce (B : Set V) ∧ q G ≤ q G₁ + q G₂ ∧
      Fintype.card A = A.card ∧ Fintype.card B = B.card ∧
      Fintype.card A + Fintype.card B = Fintype.card V + (A ∩ B).card :=
  ⟨shoreLeft G A, shoreRight G A B, le_rfl, shoreRight_le_induce G A B, q_le_shores G A B hcover hsep,
    Fintype.card_coe A, Fintype.card_coe B, card_shores A B hcover⟩

end EG184
