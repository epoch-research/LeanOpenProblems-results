import Submission.EGConvert

/-! # Transport of edge partitions along vertex embeddings

A cycle in an embedded graph only uses vertices of that graph: every list entry
is incident to its successor in the closed list. Consequently its vertex list,
and then every part of a partition, can be lifted without an ambient inverse.
This transports a single linear cost bound on `ℕ` to all finite simple graphs.
-/

namespace EG

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

namespace Transfer

theorem pathEdges_map (f : V ↪ W) : ∀ l : List V,
    pathEdges (l.map f) = (pathEdges l).map f.sym2Map
  | [] => by simp [pathEdges]
  | [_] => by simp [pathEdges]
  | a :: b :: l => by
    change insert s(f a, f b) (pathEdges ((b :: l).map f)) =
      (insert s(a, b) (pathEdges (b :: l))).map f.sym2Map
    rw [Finset.map_insert, pathEdges_map f (b :: l)]
    rfl

theorem cycEdges_map (f : V ↪ W) (l : List V) :
    cycEdges (l.map f) = (cycEdges l).map f.sym2Map := by
  simpa only [cycEdges, List.map_append, List.map_take] using pathEdges_map f (l ++ l.take 1)

theorem verts_map (f : V ↪ W) (E : Finset (Sym2 V)) :
    verts (E.map f.sym2Map) = (verts E).map f := by
  ext x
  simp only [verts, Finset.mem_biUnion, Finset.mem_map, Sym2.mem_toFinset]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
    obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
    exact ⟨y, ⟨e, he, hy⟩, rfl⟩
  · rintro ⟨y, ⟨e, he, hy⟩, rfl⟩
    exact ⟨f.sym2Map e, ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨y, hy, rfl⟩⟩

private theorem incident_append (b : V) : ∀ (l : List V) {x : V},
    x ∈ l → ∃ e ∈ pathEdges (l ++ [b]), x ∈ e
  | [], _, hx => by simp at hx
  | [a], x, hx => by
    obtain rfl : x = a := List.mem_singleton.mp hx
    exact ⟨s(x, b), by simp [pathEdges], Sym2.mem_mk_left _ _⟩
  | a :: c :: t, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨s(x, c), by simp [pathEdges], Sym2.mem_mk_left _ _⟩
    · obtain ⟨e, he, hx'⟩ := incident_append b (c :: t) hx
      exact ⟨e, Finset.mem_insert_of_mem he, hx'⟩

theorem mem_verts_cycEdges {l : List V} {x : V} (hx : x ∈ l) : x ∈ verts (cycEdges l) := by
  cases l with
  | nil => simp at hx
  | cons a l =>
    obtain ⟨e, he, hx'⟩ := incident_append a (a :: l) hx
    exact Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hx'⟩

theorem good_map_iff (f : V ↪ W) {P : Finset (Sym2 V)} :
    Good (P.map f.sym2Map) ↔ Good P := by
  constructor
  · rintro (h | ⟨l, hn, hl, he⟩)
    · left; simpa only [Finset.card_map] using h
    · have hr : l ∈ Set.range (List.map (f : V → W)) := by
        rw [Set.range_list_map]
        intro x hx
        apply Finset.coe_map_subset_range f (verts P)
        rw [← verts_map, he]
        exact mem_verts_cycEdges hx
      obtain ⟨q, rfl⟩ := hr
      exact Or.inr ⟨q, (List.nodup_map_iff f.injective).mp hn,
        by simpa only [List.length_map] using hl, Finset.map_inj.mp (he.trans (cycEdges_map f q))⟩
  · rintro (h | ⟨l, hn, hl, rfl⟩)
    · left; simpa only [Finset.card_map] using h
    · exact Or.inr ⟨l.map f, hn.map f.injective, by simpa only [List.length_map] using hl,
        (cycEdges_map f l).symm⟩

theorem partition_map_iff (f : V ↪ W) {E : Finset (Sym2 V)} {D : Finset (Finset (Sym2 V))} :
    Partition (E.map f.sym2Map) (D.map (Finset.mapEmbedding f.sym2Map).toEmbedding) ↔
      Partition E D := by
  let F := (Finset.mapEmbedding f.sym2Map).toEmbedding
  have hu : (D.map F).biUnion id = (D.biUnion id).map f.sym2Map := by
    simp only [Finset.map_eq_image, Finset.image_biUnion, Finset.biUnion_image, F,
      RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, id_eq]
  have hd : (D.map F : Set (Finset (Sym2 W))).PairwiseDisjoint id ↔
      (D : Set (Finset (Sym2 V))).PairwiseDisjoint id := by
    rw [Finset.coe_map, F.injective.injOn.pairwiseDisjoint_image]
    simp only [Set.PairwiseDisjoint, Set.Pairwise, Function.onFun, Function.comp_apply, id_eq, F,
      RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.disjoint_map]
  change Partition (E.map _) (D.map F) ↔ _
  rw [Partition, Partition, Finset.forall_mem_map, hd, hu, Finset.map_inj]
  simp only [F, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, good_map_iff]

omit [DecidableEq V] [DecidableEq W] in
theorem simple_map (f : V ↪ W) {E : Finset (Sym2 V)} (hs : simple E) : simple (E.map f.sym2Map) := by
  intro x hx
  obtain ⟨e, he, h⟩ := Finset.mem_map.mp hx
  have hm : (f.sym2Map e).IsDiag := h ▸ rfl
  have hd : e.IsDiag := (Sym2.isDiag_map f.injective).mp hm
  apply hs (e.diagElem hd)
  change Sym2.diag (e.diagElem hd) ∈ E
  rwa [Sym2.diag_diagElem]

end Transfer

/-- Relabelling a finite edge set along any vertex embedding preserves the minimum partition size. -/
theorem cost_eq_map_embedding (f : V ↪ W) (E : Finset (Sym2 V)) :
    cost (E.map f.sym2Map) = cost E := by
  let F := (Finset.mapEmbedding f.sym2Map).toEmbedding
  apply le_antisymm
  · obtain ⟨D, hD, hc⟩ := exists_partition E
    simpa only [Finset.card_map, hc] using
      cost_le_of_partition ((Transfer.partition_map_iff f).mpr hD)
  · obtain ⟨D, hD, hc⟩ := exists_partition (E.map f.sym2Map)
    have hsub : D ⊆ E.powerset.map F := by
      intro P hP
      obtain ⟨Q, hQE, hQ⟩ := Finset.subset_map_iff.mp (hD.subset hP)
      exact Finset.mem_map.mpr ⟨Q, Finset.mem_powerset.mpr hQE, hQ.symm⟩
    obtain ⟨D', _, rfl⟩ := Finset.subset_map_iff.mp hsub
    rw [← hc, Finset.card_map]
    exact cost_le_of_partition ((Transfer.partition_map_iff f).mp hD)

/-- A single bound on finite edge supports in `ℕ` works, with the same constant,
for every finite vertex type in any universe. -/
theorem uniform_of_nat (C : ℕ) (hc : ∀ E : Finset (Sym2 ℕ), simple E → cost E ≤ C * (verts E).card)
    {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) (hs : simple E) :
    cost E ≤ C * Fintype.card V := by
  let f : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  calc
    cost E = cost (E.map f.sym2Map) := (cost_eq_map_embedding f E).symm
    _ ≤ C * (verts (E.map f.sym2Map)).card := hc _ (Transfer.simple_map f hs)
    _ = C * (verts E).card := by rw [Transfer.verts_map, Finset.card_map]
    _ ≤ C * Fintype.card V := Nat.mul_le_mul_left C (Finset.card_le_univ _)

open Filter SimpleGraph

open scoped Classical in
/-- The same constant bounds the cost of every finite simple graph, including on an empty type. -/
theorem lift_linear_bound {C : ℕ}
    (h : ∀ E : Finset (Sym2 ℕ), simple E → cost E ≤ C * (verts E).card)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    cost G.edgeFinset ≤ C * Fintype.card V :=
  uniform_of_nat C h G.edgeFinset (fun _ he ↦ G.irrefl (mem_edgeFinset.mp he))

open scoped Classical in
/-- A uniform support-cost bound on `ℕ` gives the graph decomposition bound with `f n = C * n`. -/
theorem erdos_184_of_nat_cost_bound
    (hc : ∃ C : ℕ, ∀ E : Finset (Sym2 ℕ), simple E → cost E ≤ C * (verts E).card) :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph, (∀ H ∈ D, CycleOrEdge H.coe) ∧
        IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨fun n ↦ (C : ℝ) * (n : ℝ), Asymptotics.isBigO_const_mul_self _ _ _, ?_⟩
  intro V _ _ G
  obtain ⟨D, hg, hd, hcard⟩ := decomposition_card_cost G
  refine ⟨D, hg, hd, ?_⟩
  change (D.card : ℝ) ≤ (C : ℝ) * (Fintype.card V : ℝ)
  exact_mod_cast hcard.le.trans (lift_linear_bound hC G)

end EG
