import FormalConjecturesUtil

/-!
# Assembly of bounded cycle-and-edge decompositions

`CostLE G n` asserts that `G` admits a decomposition of size at most `n`.
The assembly lemma works for indexed graph pieces on different vertex types,
provided each embeds (not necessarily as an induced subgraph) in the ambient graph.
-/

open SimpleGraph
open scoped Classical

namespace Erdos184.Partition

/-- Component condition in `CostLE`. -/
abbrev Good {V : Type*} [Fintype V] (H : SimpleGraph V) : Prop :=
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

/-- Decomposition of cost at most `n` into simple cycles and single edges. -/
def CostLE {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ S ∈ D, Good S.coe) ∧ IsDecomposition G D ∧ D.card ≤ n

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Injective homomorphisms do not affect the intrinsic graph of an individual piece. -/
noncomputable def partMapIso (f : H →g G) (hf : Function.Injective f) (S : H.Subgraph) :
    S.coe ≃g (S.map f).coe where
  toEquiv := Equiv.Set.image f S.verts hf
  map_rel_iff' := by
    intro x y
    change (Relation.Map S.Adj f f (f x) (f y)) ↔ S.Adj x y
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      rwa [hf ha, hf hb] at hab
    · intro ha
      exact ⟨x, y, ha, rfl, rfl⟩

theorem Good.iso [Fintype V] [Fintype W] (e : G ≃g H) (h : Good G) : Good H := by
  rcases h with ⟨hc, hr⟩ | he
  · refine Or.inl ⟨e.connected_iff.mp hc, ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (e.degree_eq x).trans (hr x)
  · right
    exact e.card_edgeFinset_eq.symm.trans he

theorem CostLE.mono [Fintype V] {n m : ℕ} (h : CostLE G n) (hn : n ≤ m) : CostLE G m := by
  obtain ⟨D, hd, hD, hcnt⟩ := h
  exact ⟨D, hd, hD, hcnt.trans hn⟩

/-- Collect local decompositions. The indexed family may live on arbitrary vertex subtypes:
only its edge sets, transported along the given embeddings, must partition the graph. -/
theorem CostLE.assemble [Fintype V] {I : Type*} (s : Finset I)
    {X : I → Type*} [∀ i, Fintype (X i)] (P : ∀ i, SimpleGraph (X i))
    (f : ∀ i, P i →g G) (inj : ∀ i ∈ s, Function.Injective (f i)) (k : I → ℕ)
    (disj : Set.PairwiseDisjoint (s : Set I) (fun i ↦ Sym2.map (f i) '' (P i).edgeSet))
    (cover : ∀ e ∈ G.edgeSet, ∃ i ∈ s, e ∈ Sym2.map (f i) '' (P i).edgeSet)
    (bounds : ∀ i ∈ s, CostLE (P i) (k i)) : CostLE G (∑ i ∈ s, k i) := by
  classical
  choose! D hgood hdec hcard using bounds
  let F (i : I) := (D i).image (SimpleGraph.Subgraph.map (f i))
  refine ⟨s.biUnion F, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro S hS
    obtain ⟨i, hi, hS⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    exact Good.iso (partMapIso (f i) (inj i hi) T) (hgood i hi T hT)
  · intro S hS T hT hne
    obtain ⟨i, hi, hSi⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨j, hj, hTj⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hSi
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hTj
    change Disjoint ((A.map (f i)).edgeSet) ((B.map (f j)).edgeSet)
    simp only [Subgraph.edgeSet_map]
    by_cases hij : i = j
    · subst j
      exact (Set.disjoint_image_iff (Sym2.map.injective (inj i hi))).mpr <|
        (hdec i hi).1 hA hB (fun h ↦ hne (congrArg (Subgraph.map (f i)) h))
    · exact (disj hi hj hij).mono (Set.image_mono A.edgeSet_subset) (Set.image_mono B.edgeSet_subset)
  · apply Set.Subset.antisymm
    · exact Set.iUnion₂_subset (fun S _h ↦ S.edgeSet_subset)
    · intro e he
      obtain ⟨i, hi, e', he', rfl⟩ := cover e he
      rw [← (hdec i hi).2] at he'
      obtain ⟨S, hS, hs⟩ := Set.mem_iUnion₂.mp he'
      exact Set.mem_iUnion₂.mpr ⟨S.map (f i), Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_image_of_mem _ hS⟩, by
          rw [Subgraph.edgeSet_map]; exact Set.mem_image_of_mem _ hs⟩
  · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i hi ↦ ?_))
    exact Finset.card_image_le.trans (hcard i hi)

/-- Specialize `assemble` to subgraphs with a common ambient vertex type. -/
theorem CostLE.assembleLE [Fintype V] {I : Type*} (s : Finset I)
    (P : I → SimpleGraph V) (hle : ∀ i, P i ≤ G) (k : I → ℕ)
    (disj : Set.PairwiseDisjoint (s : Set I) (fun i ↦ (P i).edgeSet))
    (cover : ∀ e ∈ G.edgeSet, ∃ i ∈ s, e ∈ (P i).edgeSet)
    (bounds : ∀ i ∈ s, CostLE (P i) (k i)) : CostLE G (∑ i ∈ s, k i) := by
  let f i := Hom.ofLE (hle i)
  have hid i : Sym2.map (f i) '' (P i).edgeSet = (P i).edgeSet := by
    change Sym2.map id '' _ = _
    simp
  exact CostLE.assemble s P f (fun _ _ ↦ Function.injective_id) k (by simpa only [hid] using disj)
    (by simpa only [hid] using cover) bounds

/-- `assemble` for subgraph pieces carrying their own vertex supports. -/
theorem CostLE.assembleParts [Fintype V] {I : Type*} (s : Finset I)
    (P : I → G.Subgraph) (k : I → ℕ)
    (disj : Set.PairwiseDisjoint (s : Set I) (fun i ↦ (P i).edgeSet))
    (cover : ∀ e ∈ G.edgeSet, ∃ i ∈ s, e ∈ (P i).edgeSet)
    (bounds : ∀ i ∈ s, CostLE (P i).coe (k i)) : CostLE G (∑ i ∈ s, k i) := by
  have hid i : Sym2.map (P i).hom '' (P i).coe.edgeSet = (P i).edgeSet :=
    (P i).image_coe_edgeSet_coe
  exact CostLE.assemble s (fun i ↦ (P i).coe) (fun i ↦ (P i).hom)
    (fun i _ ↦ (P i).hom_injective) k (by simpa only [hid] using disj)
    (by simpa only [hid] using cover) bounds

/-- Binary disjoint edge union. -/
theorem CostLE.sup [Fintype V] {A B : SimpleGraph V} {k l : ℕ} (hA : CostLE A k)
    (hB : CostLE B l) (hdisj : Disjoint A.edgeSet B.edgeSet) : CostLE (A ⊔ B) (k + l) := by
  classical
  let P : Bool → SimpleGraph V := fun b ↦ if b then A else B
  let c : Bool → ℕ := fun b ↦ if b then k else l
  have hle (b) : P b ≤ A ⊔ B := by cases b <;> simp [P]
  suffices CostLE (A ⊔ B) (∑ i, c i) by simpa [Fintype.sum_bool, c] using this
  apply CostLE.assembleLE Finset.univ P hle c
  · intro i _ j _ hne
    cases i <;> cases j <;> simp_all [P, disjoint_comm]
  · intro e he
    rcases (edgeSet_sup A B ▸ he : e ∈ A.edgeSet ∪ B.edgeSet) with h | h
    · exact ⟨true, Finset.mem_univ _, h⟩
    · exact ⟨false, Finset.mem_univ _, h⟩
  · rintro (_ | _) _
    · exact hB
    · exact hA

/-- Partition into an edge subgraph and the remaining edges. -/
theorem CostLE.sdiff [Fintype V] {A : SimpleGraph V} {k l : ℕ} (hle : A ≤ G)
    (hA : CostLE A k) (hrest : CostLE (G \ A) l) : CostLE G (k + l) := by
  have hd : Disjoint A.edgeSet (G \ A).edgeSet := by
    rw [edgeSet_sdiff]
    exact Set.disjoint_sdiff_right
  have hu : A ⊔ (G \ A) = G := by rw [sup_comm, sdiff_sup_self, sup_eq_left.mpr hle]
  simpa only [hu] using hA.sup hrest hd

/-- Transport along any injective homomorphism which reaches every target edge.
It is not necessary to reach isolated vertices. -/
theorem CostLE.push [Fintype V] [Fintype W] {k : ℕ} (h : CostLE H k)
    (f : H →g G) (hinj : Function.Injective f)
    (hc : G.edgeSet ⊆ Sym2.map f '' H.edgeSet) : CostLE G k := by
  simpa using CostLE.assemble (Finset.univ : Finset Unit) (fun _ ↦ H) (fun _ ↦ f)
    (fun _ _ ↦ hinj) (fun _ ↦ k) (by simp)
    (fun e he ↦ ⟨(), Finset.mem_univ _, hc he⟩) (fun _ _ ↦ h)

/-- Restrict to the support (or any superset of it). -/
theorem CostLE.of_induce [Fintype V] {S : Set V} {k : ℕ} (hs : G.support ⊆ S)
    (h : CostLE (G.induce S) k) : CostLE G k := by
  classical
  let f := (Embedding.induce (G := G) S).toHom
  apply h.push f Subtype.val_injective
  rintro e he
  induction e using Sym2.ind with
  | _ u v =>
    have ha := G.mem_edgeSet.mp he
    let u' : S := ⟨u, hs <| G.mem_support.mpr ⟨v, ha⟩⟩
    let v' : S := ⟨v, hs <| G.mem_support.mpr ⟨u, ha.symm⟩⟩
    exact ⟨s(u', v'), (G.induce S).mem_edgeSet.mpr ha, rfl⟩

/-- Reindex the vertices of a decomposition. -/
theorem CostLE.iso [Fintype V] [Fintype W] {k : ℕ} (h : CostLE H k) (e : H ≃g G) : CostLE G k :=
  h.push e.toHom e.injective fun a ha ↦ by
    obtain ⟨b, hb⟩ := e.mapEdgeSet.surjective ⟨a, ha⟩
    exact ⟨b, b.property, congrArg Subtype.val hb⟩

/-- A graph which is itself one piece. -/
theorem CostLE.one [Fintype V] (h : Good G) : CostLE G 1 := by
  classical
  refine ⟨{⊤}, ?_, ⟨?_, ?_⟩, by simp⟩
  · rintro S hS
    obtain rfl := Finset.mem_singleton.mp hS
    exact h.iso (Subgraph.topIso (G := G)).symm
  · simp
  · simp

/-- Without any sparsity assumptions we can always pay once per edge. -/
theorem CostLE.singletons [Fintype V] (G : SimpleGraph V) : CostLE G G.edgeFinset.card := by
  classical
  let P (e : G.edgeSet) : SimpleGraph V := fromEdgeSet {e.val}
  have hP (e : G.edgeSet) : (P e).edgeSet = {e.val} := by
    change (fromEdgeSet _).edgeSet = _
    rw [edgeSet_fromEdgeSet]
    exact sdiff_eq_left.mpr (Set.disjoint_singleton_left.mpr (G.not_isDiag_of_mem_edgeSet e.2))
  have hle (i) : P i ≤ G := by
    rw [← edgeSet_subset_edgeSet, hP, Set.singleton_subset_iff]
    exact i.2
  have hgood (i) : Good (P i) := by
    refine Or.inr ?_
    have card_eq (K : SimpleGraph V) : K.edgeFinset.card = K.edgeSet.ncard :=
      edgeFinset_card.trans (Set.fintypeCard_eq_ncard _)
    exact (card_eq (P i)).trans (Set.ncard_eq_one.mpr ⟨_, hP i⟩)
  rw [edgeFinset_card, ← Finset.card_univ]
  simpa using CostLE.assembleLE Finset.univ P hle (fun _ ↦ 1)
    (by intro i _ j _ h; simpa only [hP, Set.disjoint_singleton] using fun he ↦ h (Subtype.ext he))
    (fun e he ↦ ⟨⟨e, he⟩, Finset.mem_univ _, by rw [hP]; rfl⟩)
    (fun i _ ↦ CostLE.one (hgood i))

/-- Minimum cost of a cycle-and-edge decomposition. -/
noncomputable def best [Fintype V] (G : SimpleGraph V) : ℕ :=
  Nat.find (show ∃ n, CostLE G n from ⟨_, CostLE.singletons G⟩)

theorem costLE_best [Fintype V] (G : SimpleGraph V) : CostLE G (best G) :=
  Nat.find_spec (show ∃ n, CostLE G n from ⟨_, CostLE.singletons G⟩)

theorem best_le_iff [Fintype V] {k : ℕ} : best G ≤ k ↔ CostLE G k :=
  ⟨(costLE_best G).mono, Nat.find_min' (show ∃ n, CostLE G n from ⟨_, CostLE.singletons G⟩)⟩

/-- Trivial quadratic bound. -/
theorem best_le_edges [Fintype V] (G : SimpleGraph V) : best G ≤ G.edgeFinset.card :=
  best_le_iff.mpr (CostLE.singletons G)

/-- Any bound available for isomorphic graphs or their isomorphic copies is unchanged. -/
theorem best_iso [Fintype V] [Fintype W] (e : H ≃g G) : best H = best G :=
  le_antisymm (best_le_iff.mpr <| (costLE_best G).iso e.symm)
    (best_le_iff.mpr <| (costLE_best H).iso e)

end Erdos184.Partition
