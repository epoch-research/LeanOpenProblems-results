import Submission.Packet
import Submission.PoolDefs

/-!
# Assembling local edge eliminations

Only edges actually in packets are deleted. A containing pool certifies disjointness,
not expenditure: neither a plan nor a reserved edge has to be packed. Singletons at the
end pay only for missing target edges. There are no degree, routing, or scale hypotheses.
-/

open SimpleGraph Finset

namespace EG.Elim

universe u v w
variable {V : Type u} {C : Type v} {ι : Type w}

abbrev Family (V : Type*) := Finset (Finset (Sym2 V))

/- ## Finite edge scopes -/

open scoped Classical in
/-- All actual edges with at least one end in `S`. -/
noncomputable def incEdges (G : SimpleGraph V) [Fintype G.edgeSet] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ x ∈ S, x ∈ e

open scoped Classical in
/-- Actual edges admitting an orientation from `S` to `A`. The sets may overlap. -/
noncomputable def across (G : SimpleGraph V) [Fintype G.edgeSet] (S A : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ x ∈ S, ∃ y ∈ A, e = s(x,y)

section Scopes
variable {G : SimpleGraph V} [Fintype G.edgeSet] {S A B : Finset V} {e : Sym2 V}

@[simp] theorem mem_incEdges : e ∈ incEdges G S ↔ e ∈ G.edgeSet ∧ ∃ x ∈ S, x ∈ e := by
  simp only [incEdges, mem_filter, mem_edgeFinset]

@[simp] theorem mem_across : e ∈ across G S A ↔
    e ∈ G.edgeSet ∧ ∃ x ∈ S, ∃ y ∈ A, e = s(x,y) := by
  simp only [across, mem_filter, mem_edgeFinset]

theorem mem_incEdges_iff_ends : e ∈ incEdges G S ↔ ∃ x ∈ S, ∃ y, G.Adj x y ∧ e = s(x,y) := by
  constructor
  · intro h
    obtain ⟨hG, x, hx, hxe⟩ := mem_incEdges.mp h
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    exact ⟨x, hx, y, hG, rfl⟩
  · rintro ⟨x, hx, y, hxy, rfl⟩
    exact mem_incEdges.mpr ⟨hxy, x, hx, Sym2.mem_mk_left _ _⟩

/-- The target in the endpoint formulation of `EG.LocalElim`. -/
theorem incEdges_subset_iff {E : Finset (Sym2 V)} :
    incEdges G S ⊆ E ↔ ∀ x ∈ S, ∀ y, G.Adj x y → s(x,y) ∈ E := by
  constructor
  · exact fun h x hx y hxy ↦ h (mem_incEdges_iff_ends.mpr ⟨x, hx, y, hxy, rfl⟩)
  · intro h e he
    obtain ⟨x, hx, y, hxy, rfl⟩ := mem_incEdges_iff_ends.mp he
    exact h x hx y hxy

theorem across_subset_incEdges : across G S A ⊆ incEdges G S := by
  intro e he
  obtain ⟨hG, x, hx, y, _, rfl⟩ := mem_across.mp he
  exact mem_incEdges_iff_ends.mpr ⟨x, hx, y, hG, rfl⟩

theorem across_subset_iff {E : Finset (Sym2 V)} :
    across G S A ⊆ E ↔ ∀ x ∈ S, ∀ y ∈ A, G.Adj x y → s(x,y) ∈ E := by
  constructor
  · exact fun h x hx y hy hxy ↦ h (mem_across.mpr ⟨hxy, x, hx, y, hy, rfl⟩)
  · intro h e he
    obtain ⟨hG, x, hx, y, hy, rfl⟩ := mem_across.mp he
    exact h x hx y hy hG

variable [DecidableEq V]

theorem across_union_right : across G S (A ∪ B) = across G S A ∪ across G S B := by
  ext e
  simp only [mem_across, mem_union, or_and_right, exists_or, and_or_left]

theorem incEdges_deleteEdges (D : Finset (Sym2 V)) [Fintype (G.deleteEdges D).edgeSet] :
    incEdges (G.deleteEdges D) S = incEdges G S \ D := by
  ext e
  simp only [mem_incEdges, mem_sdiff, edgeSet_deleteEdges, Set.mem_sdiff, mem_coe]
  tauto

theorem across_deleteEdges (D : Finset (Sym2 V)) [Fintype (G.deleteEdges D).edgeSet] :
    across (G.deleteEdges D) S A = across G S A \ D := by
  ext e
  simp only [mem_across, mem_sdiff, edgeSet_deleteEdges, Set.mem_sdiff, mem_coe]
  tauto

end Scopes

/- ## Union and residual algebra for packings -/

variable {G H : SimpleGraph V} {P Q : Family V} {T D : Finset (Sym2 V)}

theorem mem_packed_iff {e : Sym2 V} : e ∈ packed P ↔ ∃ A ∈ P, e ∈ A := by
  simp only [packed, mem_biUnion, id_eq]

theorem packet_subset {A : Finset (Sym2 V)} (hA : A ∈ P) : A ⊆ packed P :=
  fun _ he ↦ mem_packed_iff.mpr ⟨A, hA, he⟩

theorem packed_edges (hP : IsPacking G P) : (packed P : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨A, hA, heA⟩ := mem_packed_iff.mp he
  exact (hP.1 A hA).2 heA

/-- Move an existing family to *any* graph containing its actual packed edges. -/
theorem _root_.EG.IsPacking.on_edgeSet (hP : IsPacking H P) (hs : (packed P : Set (Sym2 V)) ⊆ G.edgeSet) :
    IsPacking G P :=
  ⟨fun A hA ↦ ⟨(hP.1 A hA).1, fun _ he ↦ hs (packet_subset hA he)⟩, hP.2⟩

/-- Deletion constrains actual packet edges, not an auxiliary footprint or a spent-edge estimate. -/
theorem isPacking_deleteEdges_iff :
    IsPacking (G.deleteEdges D) P ↔ IsPacking G P ∧ Disjoint (packed P) D := by
  constructor
  · intro h
    have hs := packed_edges h
    rw [edgeSet_deleteEdges] at hs
    exact ⟨h.on_edgeSet (fun _ he ↦ (hs he).1), disjoint_left.mpr fun _ he ↦ (hs he).2⟩
  · rintro ⟨h, hd⟩
    apply h.on_edgeSet
    rw [edgeSet_deleteEdges]
    exact fun e he ↦ ⟨packed_edges h he, disjoint_left.mp hd he⟩

theorem _root_.EG.IsPacking.of_residual_clear (hP : IsPacking G P) (hd : Disjoint (packed P) D) :
    IsPacking (G.deleteEdges D) P := isPacking_deleteEdges_iff.mpr ⟨hP, hd⟩

section Unions
variable [DecidableEq V]

theorem packed_union_eq (P Q : Family V) : packed (P ∪ Q) = packed P ∪ packed Q := by
  ext e
  simp only [mem_packed_iff, mem_union, or_and_right, exists_or]

theorem _root_.EG.IsPacking.union_of_packed_disjoint (hP : IsPacking G P) (hQ : IsPacking G Q)
    (hd : Disjoint (packed P) (packed Q)) : IsPacking G (P ∪ Q) := by
  constructor
  · exact fun A hA ↦ (mem_union.mp hA).elim (hP.1 A) (hQ.1 A)
  · rw [coe_union]
    exact hP.2.union hQ.2 fun {_} hA {_} hB _ ↦ hd.mono (packet_subset hA) (packet_subset hB)

theorem _root_.EG.IsPacking.union_residual (hP : IsPacking G P)
    (hQ : IsPacking (G.deleteEdges (packed P)) Q) : IsPacking G (P ∪ Q) := by
  obtain ⟨h, hd⟩ := isPacking_deleteEdges_iff.mp hQ
  exact hP.union_of_packed_disjoint h hd.symm

/-- A stage need only cover the part of its target that is not already packed. -/
theorem covered_after_iff : T ⊆ packed (P ∪ Q) ↔ T \ packed P ⊆ packed Q := by
  rw [packed_union_eq]
  constructor
  · intro h e he
    exact (mem_union.mp (h (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2
  · intro h e he
    by_cases hp : e ∈ packed P
    · exact mem_union_left _ hp
    · exact mem_union_right _ (h (mem_sdiff.mpr ⟨he, hp⟩))

end Unions

/- ## Using finite edge pools as graphs -/

/-- Real edge pools have no loops, so passage to `fromEdgeSet` loses nothing. -/
theorem edgeSet_of_pool (hT : (T : Set (Sym2 V)) ⊆ G.edgeSet) :
    (fromEdgeSet (T : Set (Sym2 V))).edgeSet = T := by
  rw [edgeSet_fromEdgeSet]
  exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun _ he ↦ G.not_isDiag_of_mem_edgeSet (hT he))

theorem edgeFinset_of_pool [Fintype (fromEdgeSet (T : Set (Sym2 V))).edgeSet]
    (hT : (T : Set (Sym2 V)) ⊆ G.edgeSet) : (fromEdgeSet (T : Set (Sym2 V))).edgeFinset = T := by
  ext e
  rw [mem_edgeFinset, edgeSet_of_pool hT, mem_coe]

theorem isPacking_on_pool_iff (hT : (T : Set (Sym2 V)) ⊆ G.edgeSet) :
    IsPacking (fromEdgeSet (T : Set (Sym2 V))) P ↔ IsPacking G P ∧ packed P ⊆ T := by
  constructor
  · intro h
    have hp := packed_edges h
    rw [edgeSet_of_pool hT] at hp
    exact ⟨h.on_edgeSet (hp.trans hT), hp⟩
  · rintro ⟨h, hp⟩
    exact h.on_edgeSet (by rw [edgeSet_of_pool hT]; exact hp)

/-- A stage constructed in a clear pool is a stage of the actual residual graph. -/
theorem _root_.EG.IsPacking.from_pool_clear (h : IsPacking (fromEdgeSet (T : Set (Sym2 V))) P)
    (hT : (T : Set (Sym2 V)) ⊆ G.edgeSet) (hd : Disjoint T D) : IsPacking (G.deleteEdges D) P := by
  obtain ⟨hG, hsub⟩ := (isPacking_on_pool_iff hT).mp h
  exact hG.of_residual_clear (hd.mono_left hsub)

section Indexed
variable [DecidableEq V] {I : Finset ι} {F : ι → Family V} {pool : ι → Finset (Sym2 V)}

theorem packed_biUnion_eq (I : Finset ι) (F : ι → Family V) :
    packed (I.biUnion F) = I.biUnion (fun i ↦ packed (F i)) := by
  ext e
  simp only [mem_packed_iff, mem_biUnion]
  constructor
  · rintro ⟨A, ⟨i, hi, hA⟩, he⟩; exact ⟨i, hi, A, hA, he⟩
  · rintro ⟨i, hi, A, hA, he⟩; exact ⟨A, ⟨i, hi, hA⟩, he⟩

/-- Packets from different indices need only have disjoint *packed edges*. -/
theorem isPacking_biUnion (hF : ∀ i ∈ I, IsPacking G (F i))
    (hd : Set.PairwiseDisjoint (I : Set ι) (fun i ↦ packed (F i))) : IsPacking G (I.biUnion F) := by
  constructor
  · intro A hA
    obtain ⟨i, hi, hA⟩ := mem_biUnion.mp hA
    exact (hF i hi).1 A hA
  · intro A hA B hB hne
    obtain ⟨i, hi, hAi⟩ := mem_biUnion.mp hA
    obtain ⟨j, hj, hBj⟩ := mem_biUnion.mp hB
    by_cases hij : i = j
    · subst j; exact (hF i hi).2 hAi hBj hne
    · exact (hd hi hj hij).mono (packet_subset hAi) (packet_subset hBj)

/-- Assemble packings made independently in arbitrary pairwise-disjoint colored pools.
The count bound for the very same family is `Finset.card_biUnion_le`. -/
theorem isPacking_biUnion_of_pools (hF : ∀ i ∈ I, IsPacking (fromEdgeSet (pool i : Set (Sym2 V))) (F i))
    (hE : ∀ i ∈ I, (pool i : Set (Sym2 V)) ⊆ G.edgeSet) (hd : Set.PairwiseDisjoint (I : Set ι) pool) :
    IsPacking G (I.biUnion F) := by
  have h i hi := (isPacking_on_pool_iff (hE i hi)).mp (hF i hi)
  exact isPacking_biUnion (fun i hi ↦ (h i hi).1)
    (fun i hi j hj hij ↦ (hd hi hj hij).mono (h i hi).2 (h j hj).2)

end Indexed

/-- Expose an edge pool as a subgraph of the residual, before building any packets. -/
theorem pool_le_residual (hT : (T : Set (Sym2 V)) ⊆ G.edgeSet) (hd : Disjoint T D) :
    fromEdgeSet (T : Set (Sym2 V)) ≤ G.deleteEdges D := by
  apply edgeSet_subset_edgeSet.mp
  rw [edgeSet_of_pool hT, edgeSet_deleteEdges]
  exact fun e he ↦ ⟨hT he, disjoint_left.mp hd he⟩

/- ## Splitting by colors, including colors of unordered pairs -/

section Colors
variable {α : Type u}

open scoped Classical in
/-- Pull a single color back along `tag`. In particular, `tag` can be `Sym2.map lab`. -/
noncomputable def classSlice (tag : α → C) (c : C) (E : Finset α) : Finset α := E.filter (tag · = c)

@[simp] theorem mem_classSlice {tag : α → C} {c : C} {E : Finset α} {a : α} :
    a ∈ classSlice tag c E ↔ a ∈ E ∧ tag a = c := by simp only [classSlice, mem_filter]

theorem pairwiseDisjoint_classSlice (tag : α → C) (I : Set C) (E : Finset α) :
    I.PairwiseDisjoint (fun c ↦ classSlice tag c E) := by
  classical
  exact Set.pairwiseDisjoint_filter tag I E

/-- No injectivity of `tag` is needed for disjointness of inverse images. -/
theorem disjoint_of_color_pools {tag : α → C} {X Y : Finset α} {A B : Finset C}
    (hd : Disjoint A B) (hX : ∀ a ∈ X, tag a ∈ A) (hY : ∀ a ∈ Y, tag a ∈ B) : Disjoint X Y :=
  disjoint_left.mpr fun {a} hx hy ↦ disjoint_left.mp hd (hX a hx) (hY a hy)

variable [DecidableEq α]

theorem classSlice_sdiff (tag : α → C) (c : C) (E U : Finset α) :
    classSlice tag c (E \ U) = classSlice tag c E \ U := by
  ext a
  simp only [mem_classSlice, mem_sdiff]
  tauto

theorem biUnion_classSlice {tag : α → C} {I : Finset C} {E : Finset α} (h : ∀ a ∈ E, tag a ∈ I) :
    (I.biUnion fun c ↦ classSlice tag c E) = E := by
  ext a
  constructor
  · intro ha
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp ha
    exact (mem_classSlice.mp hc).1
  · exact fun ha ↦ mem_biUnion.mpr ⟨tag a, h a ha, mem_classSlice.mpr ⟨ha, rfl⟩⟩

/-- Convert a sampled partition of the complement of `low` into the split used below.
Take `A := S ∪ Rstar ∪ R0` and `B := R1`; no disjointness proof is needed here. -/
theorem colors_of_compl_low [Fintype α] {low A B : Finset α} {lab : α → C} {L : Finset C}
    (hlow : ∀ y, y ∈ low ↔ lab y ∉ L) (hcover : A ∪ B = univ \ low) :
    ∀ y, lab y ∈ L → y ∈ A ∨ y ∈ B := by
  intro y hy
  apply mem_union.mp
  rw [hcover]
  exact mem_sdiff.mpr ⟨mem_univ _, fun h ↦ (hlow y).mp h hy⟩

end Colors

section Primary
variable [DecidableEq V] [Fintype G.edgeSet] {lab : V → C} {L : Finset C} {k Z : ℕ}
variable {S A B : Finset V} {lo star prev : Family V} {M : Finset (Sym2 V)}

/-- The primary graph for the `S`-to-`A` phase, before any closure or auxiliary edges are added.
In the first main phase use `A = S ∪ Rstar ∪ R0`; in the second one use `A = R1`. -/
noncomputable def phaseEdges (G : SimpleGraph V) [Fintype G.edgeSet] (S A : Finset V) (prev : Family V)
    (M : Finset (Sym2 V)) : Finset (Sym2 V) := across G S A \ (packed prev ∪ M)

@[simp] theorem mem_phaseEdges {e : Sym2 V} :
    e ∈ phaseEdges G S A prev M ↔ e ∈ across G S A ∧ e ∉ packed prev ∧ e ∉ M := by
  simp only [phaseEdges, mem_sdiff, mem_union, not_or]

theorem phaseEdges_subset_incEdges : phaseEdges G S A prev M ⊆ incEdges G S :=
  fun _ he ↦ across_subset_incEdges (mem_phaseEdges.mp he).1

/-- Deleting more packed or protected edges only shrinks a primary scope. For instance,
a second stage that handles *all* nonpacked edges can be used with any marks `M`. -/
theorem phaseEdges_anti {prev' : Family V} {M' : Finset (Sym2 V)}
    (hp : packed prev ⊆ packed prev') (hm : M ⊆ M') :
    phaseEdges G S A prev' M' ⊆ phaseEdges G S A prev M := by
  intro e he
  obtain ⟨ha, hn, hu⟩ := mem_phaseEdges.mp he
  exact mem_phaseEdges.mpr ⟨ha, fun h ↦ hn (hp h), fun h ↦ hu (hm h)⟩

theorem phaseGraph_le_residual : fromEdgeSet (phaseEdges G S A prev M : Set (Sym2 V)) ≤
    G.deleteEdges (packed prev) :=
  pool_le_residual (fun _ he ↦ (mem_across.mp (mem_phaseEdges.mp he).1).1)
    (disjoint_left.mpr fun {_} he ↦ (mem_phaseEdges.mp he).2.1)

/-- Coverage owed by the low phase: the other vertex has no active label. -/
def LowCovered (G : SimpleGraph V) (S : Finset V) (lab : V → C) (L : Finset C) (lo : Family V) : Prop :=
  ∀ x ∈ S, ∀ y, G.Adj x y → lab y ∉ L → s(x,y) ∈ packed lo

omit [DecidableEq V] in
theorem lowCovered_of_across {low : Finset V} (hlow : ∀ x, x ∈ low ↔ lab x ∉ L)
    (hc : across G S low ⊆ packed lo) : LowCovered G S lab L lo :=
  fun x hx y hxy hy ↦ across_subset_iff.mp hc x hx y ((hlow y).mpr hy) hxy

/-- No need to cover (or to repack) star edges which were already consumed. -/
def StarCovered (d : Pools.Data G lab L k Z) (S : Finset V) (lo star : Family V) : Prop :=
  ∀ q ∈ L, ∀ e ∈ incEdges G S, e ∈ d.star q → e ∉ packed lo → e ∈ packed star

theorem starCovered_iff (d : Pools.Data G lab L k Z) : StarCovered d S lo star ↔
    ∀ q ∈ L, d.star q ∩ incEdges G S ⊆ packed (lo ∪ star) := by
  constructor
  · intro h q hq
    apply covered_after_iff.mpr
    intro e he
    obtain ⟨he, hn⟩ := mem_sdiff.mp he
    exact h q hq e (mem_inter.mp he).2 (mem_inter.mp he).1 hn
  · intro h q hq e he hs hn
    exact covered_after_iff.mp (h q hq) (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hs, he⟩, hn⟩)

/-- Typing certificate for a remaining primary edge. Internal edges do **not** need
an ordinary pair pool; cross edges belong to the pool for their actual unordered type. -/
def InMain (d : Pools.Data G lab L k Z) (e : Sym2 V) : Prop :=
  (∀ x ∈ e, lab x ∈ L) ∧ ((Sym2.map lab e).IsDiag ∨
    (Sym2.map lab e ∈ Pools.pairTypes L ∧ e ∈ Pools.undir (d.ord (Sym2.map lab e))))

/-- After the low and star stages, every not-yet-covered incident edge is typed.
This uses only `Data.cover`, not the construction, sizes, or balance of the pools. -/
theorem residual_inMain (d : Pools.Data G lab L k Z) (hS : ∀ x ∈ S, lab x ∈ L)
    (hL : LowCovered G S lab L lo) (hStar : StarCovered d S lo star)
    {e : Sym2 V} (he : e ∈ incEdges G S) (hn : e ∉ packed (lo ∪ star)) : InMain d e := by
  obtain ⟨x, hx, y, hxy, rfl⟩ := mem_incEdges_iff_ends.mp he
  rw [packed_union_eq, mem_union, not_or] at hn
  have hy : lab y ∈ L := by
    by_contra hh
    exact hn.1 (hL x hx y hxy hh)
  refine ⟨?_, ?_⟩
  · intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hS _ hx
    · exact hy
  · simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
    by_cases hl : lab x = lab y
    · exact Or.inl hl
    · refine Or.inr ⟨(Pools.mem_pairTypes_mk _ _ _).mpr ⟨⟨hS _ hx, hy⟩, hl⟩, ?_⟩
      rcases d.cover hxy (hS _ hx) hy hl with hord | ⟨q, hq, hqE⟩
      · exact hord
      · exact False.elim (hn.2 (hStar q hq _ he hqE hn.1))

omit [DecidableEq V] in
/-- To split by a vertex color, orient a missing edge *out of* one of its selected ends.
Neither uniqueness of that orientation nor disjointness of the color classes is required. -/
theorem split_residual_across
    (hc : ∀ x ∈ S, ∀ y, G.Adj x y → s(x,y) ∉ packed prev → y ∈ A ∨ y ∈ B)
    {e : Sym2 V} (he : e ∈ incEdges G S) (hn : e ∉ packed prev) :
    e ∈ across G S A ∨ e ∈ across G S B := by
  obtain ⟨x, hx, y, hxy, rfl⟩ := mem_incEdges_iff_ends.mp he
  exact (hc x hx y hxy hn).imp (fun hy ↦ mem_across.mpr ⟨hxy, x, hx, y, hy, rfl⟩)
    (fun hy ↦ mem_across.mpr ⟨hxy, x, hx, y, hy, rfl⟩)

end Primary

/- ## Singletons for protected edges -/

/-- One distinct packet per edge. No equality decision is needed for the embedding. -/
def singletons (E : Finset (Sym2 V)) : Family V := E.map ⟨_, singleton_injective⟩

theorem mem_singletons {A : Finset (Sym2 V)} : A ∈ singletons T ↔ ∃ e ∈ T, {e} = A := mem_map

@[simp] theorem card_singletons (E : Finset (Sym2 V)) : (singletons E).card = E.card := card_map _

@[simp] theorem packed_singletons (E : Finset (Sym2 V)) : packed (singletons E) = E := by
  ext e
  constructor
  · intro he
    obtain ⟨A, hA, heA⟩ := mem_packed_iff.mp he
    obtain ⟨d, hd, rfl⟩ := mem_singletons.mp hA
    exact mem_singleton.mp heA ▸ hd
  · exact fun he ↦ mem_packed_iff.mpr ⟨{e}, mem_singletons.mpr ⟨e, he, rfl⟩, mem_singleton_self _⟩

theorem isPacking_singletons (hT : (T : Set (Sym2 V)) ⊆ G.edgeSet) : IsPacking G (singletons T) := by
  constructor
  · intro A hA
    obtain ⟨e, he, rfl⟩ := mem_singletons.mp hA
    exact ⟨Or.inl (card_singleton _), fun _ h ↦ mem_singleton.mp h ▸ hT he⟩
  · intro A hA B hB hAB
    obtain ⟨a, _, rfl⟩ := mem_singletons.mp hA
    obtain ⟨b, _, rfl⟩ := mem_singletons.mp hB
    exact disjoint_singleton.mpr (fun hab ↦ hAB (congrArg singleton hab))

section Completion
variable [DecidableEq V] {M : Finset (Sym2 V)} {K : ℕ}

/-- Retain the old family and add *only* missing target edges as singletons. -/
noncomputable def fillMissing (T : Finset (Sym2 V)) (P : Family V) : Family V := P ∪ singletons (T \ packed P)

theorem packed_fillMissing (T : Finset (Sym2 V)) (P : Family V) : packed (fillMissing T P) = packed P ∪ T := by
  rw [fillMissing, packed_union_eq, packed_singletons, union_sdiff_self_eq_union]

theorem card_fillMissing (T : Finset (Sym2 V)) (P : Family V) :
    (fillMissing T P).card = P.card + (T \ packed P).card := by
  have hd : Disjoint P (singletons (T \ packed P)) := by
    refine disjoint_left.mpr fun {A} hA h ↦ ?_
    obtain ⟨e, he, rfl⟩ := mem_singletons.mp h
    exact (mem_sdiff.mp he).2 (packet_subset hA (mem_singleton_self e))
  rw [fillMissing, card_union_of_disjoint hd, card_singletons]

theorem isPacking_fillMissing (hP : IsPacking G P) (hT : (T : Set (Sym2 V)) ⊆ G.edgeSet) :
    IsPacking G (fillMissing T P) := by
  apply hP.union_of_packed_disjoint (isPacking_singletons (fun _ he ↦ hT (mem_sdiff.mp he).1))
  rw [packed_singletons]
  exact disjoint_sdiff

/-- Only target edges among the marks need to be budgeted. Pass `T ∩ M` as the mark
set in `exists_cover_of_protected` if it has a better cardinal bound than all of `M`. -/
theorem missing_subset_marked_target (hmiss : T \ packed P ⊆ M) : T \ packed P ⊆ T ∩ M :=
  fun _ he ↦ mem_inter.mpr ⟨(mem_sdiff.mp he).1, hmiss he⟩

/-- Mark at most `K` possibly missed edges. The marks need not themselves be disjoint from
old packets, contained in the graph, or even incident to the target vertices. -/
theorem exists_cover_of_protected (hP : IsPacking G P) (hT : (T : Set (Sym2 V)) ⊆ G.edgeSet)
    (hmiss : T \ packed P ⊆ M) (hM : M.card ≤ K) :
    ∃ R : Family V, IsPacking G R ∧ T ⊆ packed R ∧ R.card ≤ P.card + K := by
  refine ⟨fillMissing T P, isPacking_fillMissing hP hT, ?_, ?_⟩
  · rw [packed_fillMissing]; exact subset_union_right
  · rw [card_fillMissing]; exact Nat.add_le_add_left ((card_le_card hmiss).trans hM) _

end Completion

/- ## Four-stage assembly -/

section Assembly
variable [DecidableEq V] [Fintype G.edgeSet] {S A B : Finset V} {M : Finset (Sym2 V)}
variable {lo star prev first second : Family V}

/-- If the two primary stages cover their respective residual scopes, only protected edges
can still be missing. The scopes may overlap; auxiliary edges packed earlier count in full. -/
theorem missing_subset_of_color_cover
    (hsplit : ∀ e ∈ incEdges G S, e ∉ packed prev → e ∈ across G S A ∨ e ∈ across G S B)
    (hfirst : phaseEdges G S A prev M ⊆ packed first)
    (hsecond : phaseEdges G S B (prev ∪ first) M ⊆ packed second) :
    incEdges G S \ packed (prev ∪ first ∪ second) ⊆ M := by
  intro e he
  obtain ⟨hi, hn⟩ := mem_sdiff.mp he
  simp only [packed_union_eq, mem_union, not_or] at hn
  by_contra hm
  rcases hsplit e hi hn.1.1 with hA | hB
  · exact hn.1.2 (hfirst (mem_phaseEdges.mpr ⟨hA, hn.1.1, hm⟩))
  · have hpre : e ∉ packed (prev ∪ first) := by simpa only [packed_union_eq, mem_union, not_or] using hn.1
    exact hn.2 (hsecond (mem_phaseEdges.mpr ⟨hB, hpre, hm⟩))

/-- Discharge the missing-edge hypothesis using active labels and a cover of active
vertices by the two primary colors. A main-phase coverage oracle may request `InMain`
for *each* primary edge (so it never needs to process a star or a low edge). -/
theorem missing_subset_of_tagged_phases {lab : V → C} {L : Finset C} {k Z : ℕ}
    (d : Pools.Data G lab L k Z) (hS : ∀ x ∈ S, lab x ∈ L)
    (hLow : LowCovered G S lab L lo) (hStar : StarCovered d S lo star)
    (hcolors : ∀ y, lab y ∈ L → y ∈ A ∨ y ∈ B)
    (hfirst : ∀ e ∈ phaseEdges G S A (lo ∪ star) M, InMain d e → e ∈ packed first)
    (hsecond : ∀ e ∈ phaseEdges G S B (lo ∪ star ∪ first) M, InMain d e → e ∈ packed second) :
    incEdges G S \ packed (lo ∪ star ∪ first ∪ second) ⊆ M := by
  have typed {e : Sym2 V} (hi : e ∈ incEdges G S) (hn : e ∉ packed (lo ∪ star)) :=
    residual_inMain d hS hLow hStar hi hn
  apply missing_subset_of_color_cover (A := A) (B := B)
  · intro e he hn
    obtain ⟨x, hx, y, hxy, rfl⟩ := mem_incEdges_iff_ends.mp he
    exact (hcolors y ((typed he hn).1 y (Sym2.mem_mk_right _ _))).imp
      (fun hy ↦ mem_across.mpr ⟨hxy, x, hx, y, hy, rfl⟩)
      (fun hy ↦ mem_across.mpr ⟨hxy, x, hx, y, hy, rfl⟩)
  · exact fun e he ↦ hfirst e he (typed (phaseEdges_subset_incEdges he) (mem_phaseEdges.mp he).2.1)
  · intro e he
    apply hsecond e he (typed (phaseEdges_subset_incEdges he) ?_)
    intro h
    exact (mem_phaseEdges.mp he).2.1 (by rw [packed_union_eq]; exact mem_union_left _ h)

/-- Assemble low, star, and both main phases, then finish just the unused protected
ports. A phase packed directly in `G` can be passed using `h.of_residual_clear hd`.
For a cardinal budget on each stage, compose the resulting inequality with addition. -/
theorem exists_all_cover_of_phases {K : ℕ} (hlo : IsPacking G lo)
    (hstar : IsPacking (G.deleteEdges (packed lo)) star)
    (hfirst : IsPacking (G.deleteEdges (packed (lo ∪ star))) first)
    (hsecond : IsPacking (G.deleteEdges (packed (lo ∪ star ∪ first))) second)
    (hmiss : incEdges G S \ packed (lo ∪ star ∪ first ∪ second) ⊆ M) (hM : M.card ≤ K) :
    ∃ P : Family V, IsPacking G P ∧ incEdges G S ⊆ packed P ∧
      P.card ≤ lo.card + star.card + first.card + second.card + K := by
  have h := ((hlo.union_residual hstar).union_residual hfirst).union_residual hsecond
  obtain ⟨P, hP, hc, hk⟩ := exists_cover_of_protected h (fun _ he ↦ (mem_incEdges.mp he).1) hmiss hM
  refine ⟨P, hP, hc, ?_⟩
  have h₁ := card_union_le lo star
  have h₂ := card_union_le (lo ∪ star) first
  have h₃ := card_union_le (lo ∪ star ∪ first) second
  omega

end Assembly

end EG.Elim
