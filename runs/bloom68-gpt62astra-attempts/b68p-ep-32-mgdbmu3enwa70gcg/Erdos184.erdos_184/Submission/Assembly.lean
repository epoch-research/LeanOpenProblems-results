import Submission.LocalDefs

/-!
# Assembly of routed fans

A segment consists of an oriented fan `a,m,b` and the route from `b` to the
next fan. Removing the last vertex of each segment assigns every junction to
exactly one segment, including the junction at the end of the cyclic batch.
-/

open SimpleGraph
open scoped Classical

universe u
namespace Weighted184

variable {V : Type u}

section Chain
variable {H : SimpleGraph V} {v : ℕ → V}

private def chain (s : ∀ k, H.Walk (v k) (v (k+1))) : ∀ n, H.Walk (v 0) (v n)
  | 0 => .nil
  | n+1 => (chain s n).append (s n)

private theorem init_append {a b c : V} (p : H.Walk a b) (q : H.Walk b c) :
    (p.append q).support.dropLast = p.support.dropLast ++ q.support.dropLast := by
  rw [Walk.support_append_eq_support_dropLast_append, List.dropLast_append_of_ne_nil q.support_ne_nil]

private theorem chain_vertex (s : ∀ k, H.Walk (v k) (v (k+1))) (n : ℕ) (x : V) :
    x ∈ (chain s n).support.dropLast ↔ ∃ k < n, x ∈ (s k).support.dropLast := by
  induction n with
  | zero => simp [chain]
  | succ n ih => rw [chain, init_append, List.mem_append, ih, Nat.exists_lt_succ_right]

private theorem chain_edge (s : ∀ k, H.Walk (v k) (v (k+1))) (n : ℕ) (e : Sym2 V) :
    e ∈ (chain s n).edgeSet ↔ ∃ k < n, e ∈ (s k).edgeSet := by
  induction n with
  | zero => simp [chain]
  | succ n ih => rw [chain, Walk.edgeSet_append, Set.mem_union, ih, Nat.exists_lt_succ_right]

private theorem chain_nodup (s : ∀ k, H.Walk (v k) (v (k+1))) (n : ℕ)
    (hn : ∀ k < n, (s k).support.dropLast.Nodup)
    (hd : ∀ k l, k < l → l < n → (s k).support.dropLast.Disjoint (s l).support.dropLast) :
    (chain s n).support.dropLast.Nodup := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain, init_append, List.nodup_append']
    refine ⟨ih (fun k hk ↦ hn k (by omega)) (fun k l hkl hl ↦ hd k l hkl (by omega)),
      hn n (by omega), ?_⟩
    intro x hx hy
    obtain ⟨k,hk,hx⟩ := (chain_vertex s n x).mp hx
    exact hd k n hk (by omega) hx hy

private theorem cyclicChain (s : ∀ k, H.Walk (v k) (v (k+1))) {n : ℕ} (hn : 0 < n)
    (hclose : v n = v 0) (hl : ∀ k < n, 3 ≤ (s k).length)
    (hs : ∀ k < n, (s k).support.dropLast.Nodup)
    (hd : ∀ k l, k < l → l < n → (s k).support.dropLast.Disjoint (s l).support.dropLast) :
    ∃ p : H.Walk (v 0) (v 0), p.IsCycle ∧
      ∀ e : Sym2 V, e ∈ p.toSubgraph.edgeSet ↔ ∃ k < n, e ∈ (s k).edgeSet := by
  let p := (chain s n).copy rfl hclose
  have hlen : 3 ≤ (chain s n).length := by
    cases n with
    | zero => omega
    | succ n => rw [chain, Walk.length_append]; have := hl n (by omega); omega
  have hplen : 3 ≤ p.length := by simpa only [p, Walk.length_copy] using hlen
  have hpn : p.support.dropLast.Nodup := by
    simpa only [p, Walk.support_copy] using chain_nodup s n hs hd
  refine ⟨p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, hplen⟩, ?_⟩
  · rw [p.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega))]
    exact p.tail_support_perm_dropLast_support.nodup_iff.mpr hpn
  · intro e
    simpa only [p, Walk.edgeSet_toSubgraph, Walk.edgeSet_copy] using chain_edge s n e

end Chain

variable {H F R : SimpleGraph V} {T : Finset V} {parts : Finset (Finset V)}
  {A : Scheme V} {E : Finset (Sym2 V)} {D : ℕ}

section Segment
variable [Fintype V] (hF : F ≤ H) (hR : R ≤ H) (h : FanPacking F T parts A E D) (r : Routes R A)

private def segment (i : A.Idx) : H.Walk (A.body i).a (A.body (A.nxt i)).a :=
  .cons (hF (h.adj i).1) (.cons (hF (h.adj i).2.1) ((r.path i).mapLe hR))

private theorem segment_edges (i : A.Idx) :
    (segment hF hR h r i).edgeSet = (↑(A.body i).edges : Set (Sym2 V)) ∪
      (r.path i).toSubgraph.edgeSet := by
  rw [segment, Walk.edgeSet_cons, Walk.edgeSet_cons, Walk.edgeSet_mapLe_eq_edgeSet,
    Walk.edgeSet_toSubgraph]
  ext e
  simp [Fan.edges, or_assoc]

private theorem segment_init (i : A.Idx) :
    (segment hF hR h r i).support.dropLast =
      (A.body i).a :: (A.body i).m :: (r.path i).support.dropLast := by
  rw [segment, Walk.support_cons, Walk.support_cons, Walk.support_mapLe_eq_support,
    List.dropLast_cons_cons, List.dropLast_cons_of_ne_nil (r.path i).support_ne_nil]

private def interior (i : A.Idx) (x : V) : Prop :=
  x ∈ (r.path i).support ∧ x ≠ (A.body i).b ∧ x ≠ (A.body (A.nxt i)).a

omit [Fintype V] in
private theorem route_init {i : A.Idx} {x : V} (hx : x ∈ (r.path i).support.dropLast) :
    x = (A.body i).b ∨ interior r i x := by
  by_cases he : x = (A.body i).b
  · exact Or.inl he
  · have hn := (r.simple i).support_nodup
    rw [← (r.path i).dropLast_support_concat] at hn
    exact Or.inr ⟨List.mem_of_mem_dropLast hx, he, fun h' ↦ hn.disjoint hx (by simp [h'])⟩

private theorem segment_vertex {i : A.Idx} {x : V}
    (hx : x ∈ (segment hF hR h r i).support.dropLast) :
    x ∈ (A.body i).verts ∨ interior r i x := by
  rw [segment_init] at hx
  simp only [List.mem_cons] at hx
  rcases hx with he | he | hx
  · exact Or.inl (by simp [he, Fan.verts])
  · exact Or.inl (by simp [he, Fan.verts])
  · rcases route_init r hx with he | hi
    · exact Or.inl (by simp [he, Fan.verts])
    · exact Or.inr hi

private theorem segment_nodup (i : A.Idx) : (segment hF hR h r i).support.dropLast.Nodup := by
  have avoid {x : V} (hv : x ∈ (A.body i).verts) (hb : x ≠ (A.body i).b) :
      x ∉ (r.path i).support.dropLast := by
    intro hx
    rcases route_init r hx with he | hi
    · exact hb he
    · exact r.avoid i i rfl x hi.1 hi.2.1 hi.2.2 hv
  rw [segment_init, List.nodup_cons, List.nodup_cons, List.mem_cons, not_or]
  exact ⟨⟨(h.adj i).1.ne, avoid (by simp [Fan.verts]) (h.adj i).2.2⟩,
    avoid (by simp [Fan.verts]) (h.adj i).2.1.ne,
    List.Nodup.sublist (List.dropLast_sublist _) (r.simple i).support_nodup⟩

private theorem segment_disjoint {i j : A.Idx} (hs : i.1 = j.1) (hne : i ≠ j) :
    (segment hF hR h r i).support.dropLast.Disjoint (segment hF hR h r j).support.dropLast := by
  intro x hx hy
  rcases segment_vertex hF hR h r hx with hx | hx <;> rcases segment_vertex hF hR h r hy with hy | hy
  · exact Finset.disjoint_left.mp (h.separate i j hs hne) hx hy
  · exact r.avoid j i hs.symm x hy.1 hy.2.1 hy.2.2 hx
  · exact r.avoid i j hs x hx.1 hx.2.1 hx.2.2 hy
  · exact r.interiors i j hs hne x hx.1 hx.2.1 hx.2.2 hy.1

private theorem segment_length (i : A.Idx) : 3 ≤ (segment hF hR h r i).length := by
  have hne : (A.body i).b ≠ (A.body (A.nxt i)).a := by
    by_cases hi : A.nxt i = i
    · rw [hi]; exact (h.adj i).2.2.symm
    · intro he
      exact Finset.disjoint_left.mp (h.separate i (A.nxt i) rfl (Ne.symm hi))
        (by simp [Fan.verts] : (A.body i).b ∈ (A.body i).verts) (by simp [he, Fan.verts])
  have hl : 0 < (r.path i).length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hne)
  simp only [segment, Walk.length_cons, Walk.length_mapLe]
  omega

end Segment

private def slot (A : Scheme V) (j : Fin A.n) (k : ℕ) : A.Idx :=
  ⟨j, ⟨k % A.len j, Nat.mod_lt _ (A.pos j)⟩⟩

private theorem nxt_slot (j : Fin A.n) (k : ℕ) : A.nxt (slot A j k) = slot A j (k+1) := by
  simp [Scheme.nxt, slot]

private theorem slot_fin (j : Fin A.n) (k : Fin (A.len j)) : slot A j k.val = ⟨j,k⟩ := by
  simp [slot, Nat.mod_eq_of_lt k.isLt]

/-- The literal edge set to be covered by the single cycle of batch `j`. -/
def assemblyBatchEdges (r : Routes R A) (j : Fin A.n) : Set (Sym2 V) :=
  ⋃ k : Fin (A.len j), (↑(A.fan j k).edges : Set (Sym2 V)) ∪ (r.path ⟨j,k⟩).toSubgraph.edgeSet

/-- Concatenating one batch in its prescribed cyclic order gives a simple cycle,
with no edges other than those of its fans and its designated routes. -/
theorem assembly_batch [Fintype V] (hF : F ≤ H) (hR : R ≤ H) (h : FanPacking F T parts A E D)
    (r : Routes R A) (j : Fin A.n) : ∃ (v : V) (p : H.Walk v v),
    p.IsCycle ∧ p.toSubgraph.edgeSet = assemblyBatchEdges r j := by
  let v := fun k : ℕ ↦ (A.body (slot A j k)).a
  let s : ∀ k : ℕ, H.Walk (v k) (v (k+1)) := fun k ↦
    (segment hF hR h r (slot A j k)).copy rfl (congrArg (fun i : A.Idx ↦ (A.body i).a) (nxt_slot j k))
  have hc : v (A.len j) = v 0 := by simp [v, slot, Scheme.body]
  have hl (k : ℕ) : 3 ≤ (s k).length := by
    simpa only [s, Walk.length_copy] using segment_length hF hR h r (slot A j k)
  have hs (k : ℕ) : (s k).support.dropLast.Nodup := by
    simpa only [s, Walk.support_copy] using segment_nodup hF hR h r (slot A j k)
  have hd (k l : ℕ) (hkl : k < l) (hl : l < A.len j) :
      (s k).support.dropLast.Disjoint (s l).support.dropLast := by
    have hne : slot A j k ≠ slot A j l := by
      intro he
      have he' := congrArg (fun i : A.Idx ↦ i.2.val) he
      exact hkl.ne (by simpa [slot, Nat.mod_eq_of_lt (hkl.trans hl), Nat.mod_eq_of_lt hl] using he')
    simpa only [s, Walk.support_copy] using segment_disjoint hF hR h r (i := slot A j k) (j := slot A j l) rfl hne
  obtain ⟨p,hp,he⟩ := cyclicChain s (A.pos j) hc (fun k _ ↦ hl k) (fun k _ ↦ hs k) hd
  refine ⟨v 0,p,hp,?_⟩
  have he' (k : Fin (A.len j)) : (s k.val).edgeSet = (↑(A.fan j k).edges : Set (Sym2 V)) ∪
      (r.path ⟨j,k⟩).toSubgraph.edgeSet := by
    simp only [s, Walk.edgeSet_copy, segment_edges]
    rw [slot_fin j k]
  ext e
  rw [he]
  constructor
  · rintro ⟨k,hk,hek⟩
    exact Set.mem_iUnion.mpr ⟨⟨k,hk⟩, he' ⟨k,hk⟩ ▸ hek⟩
  · intro hek
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hek
    exact ⟨k.val, k.isLt, (he' k).symm ▸ hk⟩

/-- Disjoint packings can be merged without requiring either to be an exact cover. -/
theorem assembly_packing_union {P Q : Blocks V} (hp : Packing H P) (hq : Packing H Q)
    (hd : Disjoint (used P) (used Q)) : Packing H (P ∪ Q) := by
  have cross {s t : Set (Sym2 V)} (hs : s ∈ P) (ht : t ∈ Q) : Disjoint s t :=
    Set.disjoint_left.mpr fun e hes het ↦ Set.disjoint_left.mp hd
      (Set.mem_iUnion₂.mpr ⟨s,hs,hes⟩) (Set.mem_iUnion₂.mpr ⟨t,ht,het⟩)
  constructor
  · intro s hs
    exact (Finset.mem_union.mp hs).elim (hp.1 s) (hq.1 s)
  · intro s hs t ht hne
    rcases Finset.mem_union.mp hs with hs | hs <;> rcases Finset.mem_union.mp ht with ht | ht
    · exact hp.2 hs ht hne
    · exact cross hs ht
    · exact (cross ht hs).symm
    · exact hq.2 hs ht hne

/-- A packing remains a packing in any supergraph on the same vertices. -/
theorem assembly_packing_mono {P : Blocks V} (hF : F ≤ H) (hp : Packing F P) : Packing H P :=
  ⟨fun s hs ↦ (hp.1 s hs).mono hF, hp.2⟩

theorem assembly_used_union (P Q : Blocks V) : used (P ∪ Q) = used P ∪ used Q := by
  ext e
  simp only [used, Set.mem_iUnion₂, Set.mem_union, Finset.mem_union]
  constructor
  · rintro ⟨s,hs | hs,he⟩
    · exact Or.inl ⟨s,hs,he⟩
    · exact Or.inr ⟨s,hs,he⟩
  · rintro (⟨s,hs,he⟩ | ⟨s,hs,he⟩)
    · exact ⟨s,Or.inl hs,he⟩
    · exact ⟨s,Or.inr hs,he⟩

private theorem packing_image {I : Type*} (S : Finset I) (f : I → Set (Sym2 V))
    (ha : ∀ i ∈ S, Atom H (f i)) (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (f i) (f j)) :
    Packing H (S.image f) := by
  constructor
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact ha i hi
  · intro t ht t' ht' hne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht'
    exact hd i hi j hj (fun he ↦ hne (congrArg f he))

/-- The exceptional singleton blocks together with one block per cyclic batch. -/
noncomputable def assemblyBlocks (E : Finset (Sym2 V)) (r : Routes R A) : Blocks V :=
  E.image (fun e ↦ ({e} : Set (Sym2 V))) ∪ Finset.univ.image (assemblyBatchEdges r)

theorem assemblyBlocks_card_le (E : Finset (Sym2 V)) (r : Routes R A) :
    (assemblyBlocks E r).card ≤ E.card + A.n := by
  apply (Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le ?_)
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (Finset.card_image_le (s := Finset.univ) (f := assemblyBatchEdges r))

private theorem used_singletons (E : Finset (Sym2 V)) :
    used (E.image (fun e ↦ ({e} : Set (Sym2 V)))) = ↑E := by
  ext e; simp [used]

private theorem used_batches (r : Routes R A) :
    used (Finset.univ.image (assemblyBatchEdges r)) = ⋃ j, assemblyBatchEdges r j := by
  ext e; simp [used]

/-- Exact accounting: every fan edge, every exceptional edge, and every edge
of each supplied route is used, and there are no other edges. -/
theorem assemblyBlocks_used (E : Finset (Sym2 V)) (r : Routes R A) :
    used (assemblyBlocks E r) = ↑E ∪ ⋃ i : A.Idx,
      (↑(A.body i).edges : Set (Sym2 V)) ∪ (r.path i).toSubgraph.edgeSet := by
  rw [assemblyBlocks, assembly_used_union, used_singletons, used_batches,
    Set.iUnion_sigma (fun i : A.Idx ↦ (↑(A.body i).edges : Set (Sym2 V)) ∪ (r.path i).toSubgraph.edgeSet)]
  rfl

variable [Fintype V]

private theorem body_subset (h : FanPacking F T parts A E D) (i : A.Idx) :
    (↑(A.body i).edges : Set (Sym2 V)) ⊆ F.edgeSet := by
  intro e he
  simp only [Finset.mem_coe, Fan.edges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact (h.adj i).1
  · exact (h.adj i).2.1

private theorem steps_disjoint (hFR : Disjoint F.edgeSet R.edgeSet)
    (h : FanPacking F T parts A E D) (r : Routes R A) {i j : A.Idx} (hne : i ≠ j) :
    Disjoint ((↑(A.body i).edges : Set (Sym2 V)) ∪ (r.path i).toSubgraph.edgeSet)
      ((↑(A.body j).edges : Set (Sym2 V)) ∪ (r.path j).toSubgraph.edgeSet) := by
  rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
  exact ⟨⟨Finset.disjoint_coe.mpr (h.fresh i j hne),
    hFR.mono (body_subset h i) (r.path j).toSubgraph.edgeSet_subset⟩,
    hFR.symm.mono (r.path i).toSubgraph.edgeSet_subset (body_subset h j), r.fresh i j hne⟩

/-- The explicit assembly is a packing in the common ambient graph. -/
theorem assemblyBlocks_packing (hF : F ≤ H) (hR : R ≤ H) (hFR : Disjoint F.edgeSet R.edgeSet)
    (h : FanPacking F T parts A E D) (r : Routes R A) : Packing H (assemblyBlocks E r) := by
  unfold assemblyBlocks
  apply assembly_packing_union
  · apply packing_image
    · intro e he
      induction e using Sym2.ind with
      | h a b =>
        have hab : H.Adj a b := hF (mem_edgeFinset.mp (h.singles he))
        exact ⟨_, Or.inr ⟨a,b,hab,rfl⟩, edgeSet_subgraphOfAdj hab⟩
    · intro i _ j _ hij
      exact Set.disjoint_singleton.mpr hij
  · apply packing_image
    · intro j _
      obtain ⟨v,p,hp,he⟩ := assembly_batch hF hR h r j
      exact ⟨p.toSubgraph, Or.inl ⟨v,p,hp,rfl⟩, he⟩
    · intro j _ l _ hjl
      apply Set.disjoint_iUnion_left.mpr
      intro k
      apply Set.disjoint_iUnion_right.mpr
      intro m
      exact steps_disjoint hFR h r (i := ⟨j,k⟩) (j := ⟨l,m⟩) (fun he ↦ hjl (congrArg Sigma.fst he))
  · rw [used_singletons, used_batches]
    apply Set.disjoint_iUnion_right.mpr
    intro j
    apply Set.disjoint_iUnion_right.mpr
    intro k
    apply Set.disjoint_union_right.mpr
    exact ⟨Finset.disjoint_coe.mpr (h.freshE ⟨j,k⟩), hFR.mono
      (fun _ he ↦ mem_edgeFinset.mp (h.singles he)) (r.path ⟨j,k⟩).toSubgraph.edgeSet_subset⟩

/-- Routed-fan assembly. All exceptional and body edges are covered, so every
`F`-edge at a target is covered. On the reservoir side only route edges are used. -/
theorem assemble_fans (hF : F ≤ H) (hR : R ≤ H) (hFR : Disjoint F.edgeSet R.edgeSet)
    (h : FanPacking F T parts A E D) (r : Routes R A) :
    ∃ P : Blocks V, Packing H P ∧ P.card ≤ E.card + A.n ∧
      (↑E : Set (Sym2 V)) ⊆ used P ∧
      (∀ i : A.Idx, (↑(A.body i).edges : Set (Sym2 V)) ⊆ used P) ∧
      (∀ x ∈ T, ∀ y, F.Adj x y → s(x,y) ∈ used P) ∧
      used P ⊆ F.edgeSet ∪ ⋃ i : A.Idx, (r.path i).toSubgraph.edgeSet := by
  have hc := assemblyBlocks_used E r
  have he : (↑E : Set (Sym2 V)) ⊆ used (assemblyBlocks E r) := by rw [hc]; exact Set.subset_union_left
  have hb (i : A.Idx) : (↑(A.body i).edges : Set (Sym2 V)) ⊆ used (assemblyBlocks E r) := by
    rw [hc]
    intro e hei
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, Or.inl hei⟩)
  refine ⟨assemblyBlocks E r, assemblyBlocks_packing hF hR hFR h r, assemblyBlocks_card_le E r, he, hb, ?_, ?_⟩
  · intro x hx y hxy
    rcases h.coverage x hx y hxy with he' | ⟨i,he'⟩
    · exact he he'
    · exact hb i he'
  · rw [hc]
    intro e hei
    rcases hei with he' | hi
    · exact Or.inl (mem_edgeFinset.mp (h.singles he'))
    · obtain ⟨i,hfi | hri⟩ := Set.mem_iUnion.mp hi
      · exact Or.inl (body_subset h i hfi)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i,hri⟩)

end Weighted184
