import Submission.PathSwitch

/-! # A bounded-endpoint family of native simple graph paths

`exists_pathFamily` discards the zero-edge lists in `Erdos184Paths.exists_paths`.
The remaining walks partition the edges, with at most two indices per vertex of the
ambient graph and at most five endpoint occurrences at any one vertex.
-/

namespace Erdos184Aux

open SimpleGraph Erdos184Paths

variable {V : Type*}

/-- Each consecutive pair of vertices is adjacent if every edge in the list's edge bag
belongs to the graph. -/
private theorem isChain_of_edgeBag (G : SimpleGraph V) :
    ∀ {l : List V}, (∀ e ∈ edgeBag l, e ∈ G.edgeSet) → l.IsChain G.Adj
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: t, h => by
    have he : edgeBag (a :: b :: t) = {s(a,b)} + edgeBag (b :: t) := rfl
    exact .cons_cons (G.mem_edgeSet.mp <| h _ (by simp [he]))
      (isChain_of_edgeBag G fun e he' => h e (by simp [he, he']))

/-- A nodup multiset sum of walk edges implies edge-disjointness of different walks. -/
theorem pairwise_disjoint_edgeSet_of_nodup {J : Type*} [Fintype J] {G : SimpleGraph V}
    {s t : J → V} (P : ∀ i, G.Walk (s i) (t i))
    (h : (∑ i, ((P i).edges : Multiset (Sym2 V))).Nodup) :
    Pairwise (fun i j => Disjoint (P i).edgeSet (P j).edgeSet) := by
  classical
  intro i j hij
  let E (k : J) : Multiset (Sym2 V) := (P k).edges
  have hle : E i + E j ≤ ∑ k, E k := by
    simpa [hij] using (Finset.sum_le_univ_sum_of_nonneg (s := {i,j}) (f := E)
      (fun _ => zero_le))
  exact Set.disjoint_left.mpr (fun _ hi hj => Multiset.disjoint_left.mp
    (Multiset.disjoint_of_nodup_add (Multiset.nodup_of_le hle h)) hi hj)

/-- The multiset partition identity also identifies the union of the walks' edge sets. -/
theorem iUnion_edgeSet_of_edges_eq {J : Type*} [Fintype J] {G : SimpleGraph V}
    {s t : J → V} (P : ∀ i, G.Walk (s i) (t i)) {E : Finset (Sym2 V)}
    (h : (∑ i, ((P i).edges : Multiset (Sym2 V))) = E.val) :
    (⋃ i, (P i).edgeSet) = (E : Set (Sym2 V)) := by
  ext e
  have hm := congrArg (fun m : Multiset (Sym2 V) => e ∈ m) h
  simpa only [Set.mem_iUnion, Walk.mem_edgeSet, Multiset.mem_sum, Finset.mem_univ,
    true_and, Multiset.mem_coe, Finset.mem_val, Finset.mem_coe, eq_iff_iff] using hm

variable [Fintype V] [DecidableEq V]

/-- A bounded-endpoint partition of all edges into nontrivial simple paths. -/
structure PathFamily (G : SimpleGraph V) [Fintype G.edgeSet] where
  ids : Finset (V × Bool)
  src : ids → V
  dst : ids → V
  paths : ∀ i, G.Walk (src i) (dst i)
  ne : ∀ i, src i ≠ dst i
  isPath : ∀ i, (paths i).IsPath
  card_le : ids.card ≤ 2 * Fintype.card V
  edges_eq : (∑ i, ((paths i).edges : Multiset (Sym2 V))) = G.edgeFinset.val
  endpoint_le : ∀ x : V,
    (∑ i, ((if src i = x then 1 else 0) + (if dst i = x then 1 else 0))) ≤ 5

namespace PathFamily

variable {G : SimpleGraph V} [Fintype G.edgeSet] (F : PathFamily G)

/-- All walks in the family traverse at least one edge. -/
theorem not_nil (i : F.ids) : ¬ (F.paths i).Nil := Walk.not_nil_of_ne (F.ne i)

/-- Different indices never use the same edge. -/
theorem pairwise_disjoint : Pairwise (fun i j => Disjoint (F.paths i).edgeSet (F.paths j).edgeSet) :=
  pairwise_disjoint_edgeSet_of_nodup F.paths (F.edges_eq ▸ G.edgeFinset.nodup)

/-- Every graph edge occurs in the family. -/
theorem iUnion_edgeSet : (⋃ i, (F.paths i).edgeSet) = G.edgeSet :=
  (iUnion_edgeSet_of_edges_eq F.paths F.edges_eq).trans G.coe_edgeFinset

/-- Existence of the bundled path partition, also for the empty vertex type. -/
theorem nonempty (G : SimpleGraph V) [Fintype G.edgeSet] : Nonempty (PathFamily G) := by
  classical
  obtain ⟨p, he, hb⟩ := exists_paths G
  have chain (i : V × Bool) : (p.seq i).IsChain G.Adj := by
    apply isChain_of_edgeBag
    intro e hi
    apply SimpleGraph.mem_edgeFinset.mp
    change e ∈ G.edgeFinset.val
    rw [← he, Paths.edges, Multiset.mem_sum]
    exact ⟨i, Finset.mem_univ _, hi⟩
  let s (i : V × Bool) := (p.seq i).head (p.ne_nil i)
  let t (i : V × Bool) := (p.seq i).getLast (p.ne_nil i)
  let W (i : V × Bool) : G.Walk (s i) (t i) := Walk.ofSupport _ (p.ne_nil i) (chain i)
  have hsupp (i) : (W i).support = p.seq i := Walk.support_ofSupport ..
  have hpath (i) : (W i).IsPath := Walk.IsPath.mk' ((hsupp i) ▸ p.nodup i)
  have hw (i) : ((W i).edges : Multiset (Sym2 V)) = edgeBag (p.seq i) := by
    rw [Walk.edges_eq_zipWith_support, hsupp, edgeBag, List.map_uncurry_zip_eq_zipWith]
  -- A simple path has equal endpoints precisely when its edge list is empty.
  let I := Finset.univ.filter (fun i => s i ≠ t i)
  have memI (i) : i ∈ I ↔ s i ≠ t i := by simp [I]
  refine ⟨{ ids := I, src := fun i => s i.val, dst := fun i => t i.val,
            paths := fun i => W i.val, ne := fun i => (memI i.val).mp i.prop,
            isPath := fun i => hpath i.val, card_le := ?_, edges_eq := ?_, endpoint_le := ?_ }⟩
  · simpa only [path_index_card] using I.card_le_univ
  · rw [Finset.sum_coe_sort I (fun i => ((W i).edges : Multiset (Sym2 V)))]
    calc
      _ = ∑ i, ((W i).edges : Multiset (Sym2 V)) := by
        apply Finset.sum_subset I.subset_univ
        intro i _ hi
        have hn := (hpath i).nil_iff_eq.mpr (by simpa [memI] using hi)
        rw [Walk.edges_eq_nil.mpr hn]; rfl
      _ = G.edgeFinset.val := by simpa only [hw, Paths.edges] using he
  · intro x
    let _ : Inhabited V := ⟨x⟩
    let f (i : V × Bool) : ℕ := (if s i = x then 1 else 0) + (if t i = x then 1 else 0)
    change (∑ i : I, f i.val) ≤ 5
    rw [Finset.sum_coe_sort]
    apply (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans
    have hfirst i : endAt (p.seq i) false = s i := by
      simp [endAt, s, List.head?_eq_some_head (p.ne_nil i)]
    have hlast i : endAt (p.seq i) true = t i := by
      simp [endAt, t, List.getLast?_eq_some_getLast (p.ne_nil i)]
    simpa only [Paths.ends, Multiset.count_sum', Multiset.count_add, Multiset.count_singleton,
      hfirst, hlast, f, @eq_comm V x] using hb x

end PathFamily

/-- Every finite simple graph admits at most `2 * |V|` nontrivial edge-disjoint simple paths
covering exactly its edges, with endpoint multiplicity at most five. -/
theorem exists_pathFamily (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ (I : Finset (V × Bool)) (s t : I → V) (P : ∀ i, G.Walk (s i) (t i)),
      (∀ i, s i ≠ t i) ∧ (∀ i, (P i).IsPath) ∧ I.card ≤ 2 * Fintype.card V ∧
      (∑ i, ((P i).edges : Multiset (Sym2 V))) = G.edgeFinset.val ∧
      (∀ x : V, (∑ i, ((if s i = x then 1 else 0) + (if t i = x then 1 else 0))) ≤ 5) ∧
      Pairwise (fun i j => Disjoint (P i).edgeSet (P j).edgeSet) ∧
      (⋃ i, (P i).edgeSet) = G.edgeSet := by
  obtain ⟨F⟩ := PathFamily.nonempty G
  exact ⟨F.ids, F.src, F.dst, F.paths, F.ne, F.isPath, F.card_le, F.edges_eq,
    F.endpoint_le, F.pairwise_disjoint, F.iUnion_edgeSet⟩

open scoped Classical in
/-- The paths of the graph induced on `X`, with both walks and indices projected to the
ambient graph. Only edges whose two ends lie in `X` are covered. -/
theorem exists_pathFamily_induce (G : SimpleGraph V) (X : Finset V) :
    ∃ (I : Finset (V × Bool)) (s t : I → V) (P : ∀ i, G.Walk (s i) (t i)),
      (∀ i, s i ≠ t i) ∧ (∀ i, (P i).IsPath) ∧ I.card ≤ 2 * X.card ∧
      (∑ i, ((P i).edges : Multiset (Sym2 V))) =
        (G.induce (X : Set V)).edgeFinset.val.map (Sym2.map (Subtype.val : X → V)) ∧
      (∀ x : V, (∑ i, ((if s i = x then 1 else 0) + (if t i = x then 1 else 0))) ≤ 5) ∧
      Pairwise (fun i j => Disjoint (P i).edgeSet (P j).edgeSet) ∧
      (⋃ i, (P i).edgeSet) = G.edgeSet ∩ (X : Set V).sym2 ∧
      (∀ i v, v ∈ (P i).support → v ∈ X) ∧ (∀ i ∈ I, i.1 ∈ X) := by
  classical
  obtain ⟨F⟩ := PathFamily.nonempty (G.induce (X : Set V))
  let e : (X × Bool) ↪ (V × Bool) := (Function.Embedding.subtype _).prodMap (.refl _)
  let I := F.ids.map e
  let k : I ≃ F.ids := (Finset.equivMap e F.ids).symm
  let f : G.induce (X : Set V) →g G := (SimpleGraph.Embedding.induce (X : Set V)).toHom
  let s (i : I) : V := F.src (k i)
  let t (i : I) : V := F.dst (k i)
  let Q (j : F.ids) := (F.paths j).map f
  let P (i : I) : G.Walk (s i) (t i) := Q (k i)
  have hsum : (∑ i, ((P i).edges : Multiset (Sym2 V))) =
      (G.induce (X : Set V)).edgeFinset.val.map (Sym2.map (Subtype.val : X → V)) := by
    let g := Multiset.mapAddMonoidHom (Sym2.map (Subtype.val : X → V))
    have hQ (j) : ((Q j).edges : Multiset (Sym2 V)) = g ((F.paths j).edges) := by
      exact congrArg (fun l : List (Sym2 V) => (l : Multiset (Sym2 V)))
        (Walk.edges_map f (F.paths j))
    change (∑ i : I, ((Q (k i)).edges : Multiset (Sym2 V))) = _
    rw [k.sum_comp (fun j => ((Q j).edges : Multiset (Sym2 V)))]
    simp_rw [hQ]
    exact (map_sum g (fun j => ((F.paths j).edges : Multiset (Sym2 X))) Finset.univ).symm.trans
      (congrArg g F.edges_eq)
  refine ⟨I, s, t, P, (fun i h => F.ne (k i) (Subtype.ext h)),
    (fun i => (F.isPath (k i)).map (f := f) Subtype.val_injective), ?_, hsum, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [I] using F.card_le
  · intro x
    let g (j : F.ids) : ℕ := (if (F.src j : V) = x then 1 else 0) +
      (if (F.dst j : V) = x then 1 else 0)
    change (∑ i : I, g (k i)) ≤ 5
    rw [k.sum_comp g]
    by_cases hx : x ∈ X
    · simpa only [g, Subtype.ext_iff] using F.endpoint_le ⟨x, hx⟩
    · have hn (y : X) : (y : V) ≠ x := fun h => hx (h ▸ y.prop)
      simp [g, hn]
  · apply pairwise_disjoint_edgeSet_of_nodup
    rw [hsum]
    exact Multiset.Nodup.map (Sym2.map.injective Subtype.val_injective) (Finset.nodup _)
  · have hmap := congrArg Finset.val (SimpleGraph.map_edgeFinset_induce (s := (X : Set V)) (G := G))
    rw [Finset.toFinset_coe, Finset.map_val] at hmap
    have hm : (G.induce (X : Set V)).edgeFinset.val.map (Sym2.map (Subtype.val : X → V)) =
        (G.edgeFinset ∩ X.sym2).val := by
      convert! hmap using 2
      congr!
    simpa only [Finset.coe_inter, G.coe_edgeFinset, Finset.coe_sym2] using
      (iUnion_edgeSet_of_edges_eq P (hsum.trans hm))
  · intro i v hv
    have hv' : v ∈ (F.paths (k i)).support.map f := (Walk.support_map f _).symm ▸ hv
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv'
    exact y.prop
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.1.prop

end Erdos184Aux
