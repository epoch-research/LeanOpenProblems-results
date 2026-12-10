import Submission.Interfaces

/-! # Closing rings of paths

We concatenate the pieces of a block, alternating with their connectors. In the
list of visited vertices, omit the initial vertex of each walk. This counts a
joint just once, including at the wrap from the last connector to the first
piece. Edge lists, on the other hand, concatenate without any omissions.
-/

open SimpleGraph Finset

namespace EG184

variable {V : Type*} {F H : SimpleGraph V}

/-- Concatenate a linearly indexed chain, recording exactly its vertices after
its starting point, and its edges, in traversal order. -/
private theorem exists_chain {G : SimpleGraph V} (v : ℕ → V) {n : ℕ}
    (p : (i : Fin n) → G.Walk (v i.val) (v (i.val + 1))) :
    ∃ c : G.Walk (v 0) (v n),
      c.support.tail = (List.ofFn fun i => (p i).support.tail).flatten ∧
      c.edges = (List.ofFn fun i => (p i).edges).flatten := by
  induction n with
  | zero => exact ⟨.nil, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨c, hv, he⟩ := ih (fun i => p i.castSucc)
    refine ⟨c.append (p (Fin.last n)), ?_, ?_⟩
    · rw [Walk.tail_support_append, hv, List.ofFn_succ', List.concat_eq_append, List.flatten_concat]
    · rw [Walk.edges_append, he, List.ofFn_succ', List.concat_eq_append, List.flatten_concat]

/-- The same disjoint-list calculation applies to the edge lists and to the
support tails. Disjointness across the two families includes equal indices. -/
private theorem nodup_rows {α : Type*} {n : ℕ} {a b : Fin n → List α}
    (ha : ∀ i, (a i).Nodup) (hb : ∀ i, (b i).Nodup)
    (haa : Pairwise fun i j => (a i).Disjoint (a j))
    (hbb : Pairwise fun i j => (b i).Disjoint (b j))
    (hab : ∀ i j, (a i).Disjoint (b j)) :
    (List.ofFn fun i => a i ++ b i).flatten.Nodup := by
  apply List.nodup_flatten.mpr
  constructor
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact List.nodup_append'.mpr ⟨ha i, hb i, hab i i⟩
  · apply List.pairwise_ofFn.mpr
    intro i j hij
    simp only [List.disjoint_append_left, List.disjoint_append_right]
    exact ⟨⟨haa hij.ne, (hab j i).symm⟩, ⟨hab i j, hbb hij.ne⟩⟩

private theorem mem_rows {α : Type*} {n : ℕ} {a b : Fin n → List α} {x : α} :
    x ∈ (List.ofFn fun i => a i ++ b i).flatten ↔ (∃ i, x ∈ a i) ∨ ∃ i, x ∈ b i := by
  constructor
  · intro h
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact (List.mem_append.mp hx).imp (fun h => ⟨i, h⟩) (fun h => ⟨i, h⟩)
  · rintro (⟨i, h⟩ | ⟨i, h⟩)
    · exact List.mem_flatten_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩) (List.mem_append_left _ h)
    · exact List.mem_flatten_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩) (List.mem_append_right _ h)

private theorem disjoint_edges_of_disjoint_visits {G J : SimpleGraph V} {u v x y : V}
    {a : G.Walk u v} {b : J.Walk x y} (h : a.support.Disjoint b.support) :
    a.edges.Disjoint b.edges := by
  intro e
  induction e using Sym2.ind with
  | h z w =>
    exact fun ha hb => h (a.fst_mem_support_of_mem_edges ha) (b.fst_mem_support_of_mem_edges hb)

private theorem start_notMem_tail {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : u ∉ p.support.tail := by
  have hn := hp.support_nodup
  rw [← p.cons_tail_support] at hn
  exact hn.notMem

namespace RingBlock

variable (B : RingBlock F)

/-- The oriented walks required to close a block. -/
abbrev Connectors (H : SimpleGraph V) :=
  (i : Fin B.size) → H.Walk (B.path i).dst (B.path (B.next i)).src

theorem graph_le : B.graph ≤ F := iSup_le fun i => (B.path i).walk.toSubgraph.spanningCoe_le

theorem mem_vertices_of_mem_support {i : Fin B.size} {z : V} (hz : z ∈ (B.path i).walk.support) :
    z ∈ B.vertices := by
  classical
  exact mem_biUnion.mpr ⟨i, mem_univ _, List.mem_toFinset.mpr hz⟩

private theorem disjoint_visits {i j : Fin B.size} (hij : i ≠ j) :
    (B.path i).walk.support.Disjoint (B.path j).walk.support := by
  classical
  exact List.disjoint_toFinset_iff_disjoint.mp (B.separate hij)

/-- No piece's exit is any piece's entry, including in a singleton block. -/
theorem dst_ne_src (i j : Fin B.size) : (B.path i).dst ≠ (B.path j).src := by
  obtain rfl | h := eq_or_ne i j
  · exact (B.nontriv i).symm
  · intro he
    apply B.disjoint_visits h (B.path i).walk.end_mem_support
    rw [he]
    exact (B.path j).walk.start_mem_support

/-- Closed concatenation before proving simplicity. Index modulo `size` only
at the joints; endpoint casts do not affect either of the lists. -/
private theorem stitched_walk (q : B.Connectors H) :
    ∃ (x : V) (c : (F ⊔ H).Walk x x),
      c.support.tail =
        (List.ofFn fun i => (B.path i).walk.support.tail ++ (q i).support.tail).flatten ∧
      c.edges = (List.ofFn fun i => (B.path i).walk.edges ++ (q i).edges).flatten := by
  let idx (k : ℕ) : Fin B.size := ⟨k % B.size, Nat.mod_lt _ B.pos⟩
  let v (k : ℕ) := (B.path (idx k)).src
  have hi (i : Fin B.size) : idx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hn (i : Fin B.size) : (B.path (B.next i)).src = v (i.val + 1) := rfl
  have hclose : v B.size = v 0 := by simp [v, idx]
  let p (i : Fin B.size) : (F ⊔ H).Walk (v i.val) (v (i.val + 1)) :=
    (((B.path i).walk.mapLe (show F ≤ F ⊔ H from le_sup_left)).append
      ((q i).mapLe le_sup_right)).copy (congrArg (fun j => (B.path j).src) (hi i).symm) (hn i)
  obtain ⟨w, hv, he⟩ := exists_chain v p
  refine ⟨v 0, w.copy rfl hclose, ?_, ?_⟩
  · simpa only [Walk.support_copy, p, Walk.tail_support_append, Walk.support_mapLe_eq_support] using hv
  · simpa only [Walk.edges_copy, p, Walk.edges_append, Walk.edges_mapLe_eq_edges] using he

variable (q : B.Connectors H)

open Classical in
/-- The closed concatenation is a simple cycle with exactly the prescribed
footprint. Only within-block connector supports have to be disjoint. -/
theorem exists_cycle
    (hp : ∀ i, (q i).IsPath)
    (hedge : ∀ i, Disjoint (Routing.footprint (q i)) B.graph)
    (havoid : ∀ i z, z ∈ (q i).support → z ≠ (B.path i).dst →
      z ≠ (B.path (B.next i)).src → z ∉ B.vertices)
    (hsep : Pairwise fun i j => Disjoint (q i).support.toFinset (q j).support.toFinset) :
    ∃ (x : V) (c : (F ⊔ H).Walk x x), c.IsCycle ∧
      Routing.footprint c = B.graph ⊔ ⨆ i, Routing.footprint (q i) := by
  obtain ⟨x, c, hv, he⟩ := B.stitched_walk q
  have hqq {i j : Fin B.size} (hij : i ≠ j) : (q i).support.Disjoint (q j).support :=
    List.disjoint_toFinset_iff_disjoint.mp (hsep hij)
  -- The only block vertex left in a connector tail can be the next source,
  -- and that source is omitted from the corresponding piece tail.
  have hcross (i j : Fin B.size) : (B.path i).walk.support.tail.Disjoint (q j).support.tail := by
    intro z hz hqz
    have hzi := List.mem_of_mem_tail hz
    have hne : z ≠ (B.path j).dst := fun h => start_notMem_tail (hp j) (h ▸ hqz)
    by_cases h : z = (B.path (B.next j)).src
    · by_cases hij : i = B.next j
      · subst i
        exact start_notMem_tail (B.path (B.next j)).isPath (h ▸ hz)
      · exact B.disjoint_visits hij hzi (h ▸ (B.path (B.next j)).walk.start_mem_support)
    · exact havoid j z (List.mem_of_mem_tail hqz) hne h (B.mem_vertices_of_mem_support hzi)
  have hecross (i j : Fin B.size) : (B.path i).walk.edges.Disjoint (q j).edges := by
    have hle : Routing.footprint (B.path i).walk ≤ B.graph :=
      le_iSup (fun k => Routing.footprint (B.path k).walk) i
    have hd := disjoint_edgeSet.mpr ((hedge j).symm.mono_left hle)
    rw [Routing.footprint_edgeSet, Routing.footprint_edgeSet] at hd
    exact Set.disjoint_left.mp hd
  refine ⟨x, c, (Walk.isCycle_def c).mpr ⟨⟨?_⟩, ?_, ?_⟩, ?_⟩
  · rw [he]
    exact nodup_rows (fun i => (B.path i).isPath.isTrail.edges_nodup)
      (fun i => (hp i).isTrail.edges_nodup)
      (fun _ _ hij => disjoint_edges_of_disjoint_visits (B.disjoint_visits hij))
      (fun _ _ hij => disjoint_edges_of_disjoint_visits (hqq hij)) hecross
  · let i : Fin B.size := ⟨0, B.pos⟩
    have hm : (B.path i).dst ∈ c.support.tail := hv ▸ mem_rows.mpr
      (Or.inl ⟨i, (B.path i).walk.end_mem_tail_support_of_ne (B.nontriv i)⟩)
    rintro rfl
    simp at hm
  · rw [hv]
    exact nodup_rows (fun i => (B.path i).isPath.support_nodup.tail)
      (fun i => (hp i).support_nodup.tail)
      (fun _ _ hij _ hi hj =>
        B.disjoint_visits hij (List.mem_of_mem_tail hi) (List.mem_of_mem_tail hj))
      (fun _ _ hij _ hi hj => hqq hij (List.mem_of_mem_tail hi) (List.mem_of_mem_tail hj)) hcross
  · apply edgeSet_inj.mp
    ext e
    simp only [graph, edgeSet_sup, edgeSet_iSup, Set.mem_union, Set.mem_iUnion,
      Routing.footprint_edgeSet, Walk.mem_edgeSet, he, mem_rows]

variable [Fintype V]

open Classical in
/-- A completed ring uses one piece of the decomposition budget. -/
theorem fits
    (hp : ∀ i, (q i).IsPath)
    (hedge : ∀ i, Disjoint (Routing.footprint (q i)) B.graph)
    (havoid : ∀ i z, z ∈ (q i).support → z ≠ (B.path i).dst →
      z ≠ (B.path (B.next i)).src → z ∉ B.vertices)
    (hsep : Pairwise fun i j => Disjoint (q i).support.toFinset (q j).support.toFinset) :
    Fits (B.graph ⊔ ⨆ i, Routing.footprint (q i)) 1 := by
  obtain ⟨_, _, hc, hfoot⟩ := B.exists_cycle q hp hedge havoid hsep
  exact hfoot ▸ fits_cycle hc

end RingBlock

namespace RingPlan

variable {W : Finset V} {P} (T : RingPlan F W P)

/-- A connector for every labelled gap in the plan. -/
abbrev Connectors (H : SimpleGraph V) :=
  (ij : T.Labels) → H.Walk (T.exits ij) (T.entries ij)

variable (q : T.Connectors H)

/-- The edges consumed from the connector graph, on the ambient vertex type. -/
noncomputable def connectorGraph : SimpleGraph V := ⨆ ij, Routing.footprint (q ij)

theorem covered_le : T.covered ≤ F := iSup_le fun i => (T.block i).graph_le

theorem connectorGraph_le : T.connectorGraph q ≤ H :=
  iSup_le fun ij => (q ij).toSubgraph.spanningCoe_le

theorem connectorGraph_disjoint (hedge : ∀ ij, Disjoint (Routing.footprint (q ij)) F) :
    Disjoint (T.connectorGraph q) F := iSup_disjoint_iff.mpr hedge

/-- In particular one can use any common allowed vertex set for the routing. -/
theorem connectorGraph_support_subset {S : Set V}
    (hin : ∀ ij z, z ∈ (q ij).support → z ∈ S) : (T.connectorGraph q).support ⊆ S := by
  intro z hz
  obtain ⟨w, hw⟩ := (mem_support _).mp hz
  obtain ⟨ij, hij⟩ := iSup_adj.mp hw
  exact hin ij z ((q ij).mem_support_of_adj_toSubgraph hij)

theorem connectorGraph_support_subset_of_cluster
    (hin : ∀ ij z, z ∈ (q ij).support → z ∈ T.cluster ij.1 ij.2) :
    (T.connectorGraph q).support ⊆ (W : Set V) := by
  classical
  exact T.connectorGraph_support_subset q fun ij z hz => P.le (T.member ij.1 ij.2) (hin ij z hz)

variable [Fintype V]

open Classical in
/-- Complete all the rings and pay for the uncovered edges as singles. Rings
can meet at vertices: disjointness *between* rings is only edge-disjointness. -/
theorem fits
    (hp : ∀ ij, (q ij).IsPath)
    (hedge : ∀ ij, Disjoint (Routing.footprint (q ij)) F)
    (hpair : Pairwise fun a b => Disjoint (Routing.footprint (q a)) (Routing.footprint (q b)))
    (havoid : ∀ ij z, z ∈ (q ij).support → z ≠ T.exits ij → z ≠ T.entries ij →
      z ∉ (T.block ij.1).vertices)
    (hsep : ∀ i, Pairwise fun j k : Fin (T.block i).size =>
      Disjoint (q ⟨i, j⟩).support.toFinset (q ⟨i, k⟩).support.toFinset) :
    Fits (F ⊔ T.connectorGraph q) (T.count + T.singles) := by
  let Q (i : Fin T.count) := ⨆ j : Fin (T.block i).size, Routing.footprint (q ⟨i, j⟩)
  let R (i : Fin T.count) := (T.block i).graph ⊔ Q i
  have hQ (i) : Disjoint (Q i) F := iSup_disjoint_iff.mpr fun j => hedge ⟨i, j⟩
  have hQQ : Pairwise fun i k => Disjoint (Q i) (Q k) := by
    intro i k hik
    exact iSup_disjoint_iff.mpr fun j => disjoint_iSup_iff.mpr fun l =>
      hpair (show (⟨i, j⟩ : T.Labels) ≠ ⟨k, l⟩ from fun e => hik (congrArg Sigma.fst e))
  have hRR : Pairwise fun i k => Disjoint (R i) (R k) := by
    intro i k hik
    exact disjoint_sup_left.mpr
      ⟨disjoint_sup_right.mpr ⟨T.disj hik, (hQ k).symm.mono_left (T.block i).graph_le⟩,
       disjoint_sup_right.mpr ⟨(hQ i).mono_right (T.block k).graph_le, hQQ hik⟩⟩
  have hr (i : Fin T.count) : Fits (R i) 1 :=
    (T.block i).fits (fun j => q ⟨i, j⟩) (fun j => hp ⟨i, j⟩)
      (fun j => (hedge ⟨i, j⟩).mono_right (T.block i).graph_le) (fun j => havoid ⟨i, j⟩) (hsep i)
  have hunion : (⨆ i, R i) = T.covered ⊔ T.connectorGraph q := by
    rw [connectorGraph, iSup_sigma]
    exact iSup_sup_eq
  have hcycles : Fits (T.covered ⊔ T.connectorGraph q) T.count := by
    rw [← hunion]
    simpa using fits_iSup R (fun _ => 1) hRR hr
  have hd : Disjoint (T.covered ⊔ T.connectorGraph q) (F \ T.covered) :=
    disjoint_sup_left.mpr
      ⟨disjoint_sdiff_self_right, (T.connectorGraph_disjoint q hedge).mono_right sdiff_le⟩
  have heq : (T.covered ⊔ T.connectorGraph q) ⊔ (F \ T.covered) = F ⊔ T.connectorGraph q := by
    rw [sup_right_comm, sup_sdiff_cancel_right T.covered_le]
  exact heq ▸ fits_sup hd hcycles (fits_singles (F \ T.covered))

end RingPlan

end EG184
