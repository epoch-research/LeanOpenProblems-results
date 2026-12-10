import Submission.PathOuter
import Submission.PathFamily

/-! # Exact path partitions from pivot insertion and the forest case -/

namespace EGPath
open SimpleGraph
universe u
variable {V : Type u}

open scoped Classical in
/-- Forest base case, retaining singleton words so that every vertex has an end. -/
def ForestWords (V : Type u) [Fintype V] : Prop := ∀ (G : SimpleGraph V), G.IsAcyclic →
  ∃ m ≤ Fintype.card V, ∃ p : Fin m → List V, (∀ i, Simple (p i)) ∧
    (∀ x, x ∈ endSum p ∧ (endSum p).count x ≤ 2) ∧ edgeSum p = G.edgeFinset.val

/-- Inserting successive fresh edges preserves the end multiset augmented by one copy
of the current pivot. Thus only the current pivot may be missing from the word ends. -/
private theorem insert_walk_at {I : Type*} [Fintype I] (hins : CanInsertAt I V)
    {G : SimpleGraph V} {a b : V} (w : G.Walk a b) (p : I → List V)
    (hp : ∀ i, Simple (p i)) (hn : ((w.edges : Multiset _) + edgeSum p).Nodup)
    (hs : ∀ x, x ∈ endSum p + {a}) :
    ∃ q : I → List V, (∀ i, Simple (q i)) ∧
      edgeSum q = (w.edges : Multiset _) + edgeSum p ∧ endSum q + {b} = endSum p + {a} := by
  classical
  induction w generalizing p with
  | nil => exact ⟨p, hp, by simp, rfl⟩
  | @cons a b c hab w ih =>
    have hd : s(a,b) ∉ (w.edges : Multiset _) + edgeSum p ∧
        ((w.edges : Multiset _) + edgeSum p).Nodup := by
      simpa only [Walk.edges_cons, ← Multiset.cons_coe, Multiset.cons_add, Multiset.nodup_cons]
        using hn
    obtain ⟨q, hq, he, ht⟩ := hins p a b hp (Multiset.nodup_add.mp hd.2).2.1 hab.ne
      (fun h ↦ hd.1 (Multiset.mem_add.mpr (Or.inr h))) (fun x hx ↦ by simpa [hx] using hs x)
    have E : (w.edges : Multiset _) + edgeSum q = ((w.cons hab).edges : Multiset _) + edgeSum p := by
      rw [he, Walk.edges_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]
      ac_rfl
    obtain ⟨r, hr, her, htr⟩ := ih q hq (E ▸ hn) (fun x ↦ by rw [ht]; exact hs x)
    exact ⟨r, hr, her.trans E, htr.trans ht⟩

open scoped Classical in
/-- Reinserting a deleted cycle preserves all end loads, since the initial and final pivots
coincide. The only change is to add the edges of the cycle back to the partition. -/
private theorem exact_words [Fintype V] (G : SimpleGraph V)
    (hins : ∀ m, CanInsertAt (Fin m) V) (hforest : ForestWords V) :
    ∃ m ≤ Fintype.card V, ∃ p : Fin m → List V, (∀ i, Simple (p i)) ∧
      (∀ x, x ∈ endSum p ∧ (endSum p).count x ≤ 2) ∧ edgeSum p = G.edgeFinset.val := by
  classical
  by_cases ha : G.IsAcyclic
  · exact hforest G ha
  simp only [IsAcyclic, not_forall, not_not] at ha
  obtain ⟨v, w, hw⟩ := ha
  let C : Finset (Sym2 V) := ⟨w.edges, hw.edges_nodup⟩
  let H := G.deleteEdges C
  let : DecidableRel H.Adj := fun _ _ ↦ Classical.propDecidable _
  have hsub : C ⊆ G.edgeFinset := fun _ he ↦ mem_edgeFinset.mpr (w.edges_subset_edgeSet he)
  have hC : C.Nonempty := ⟨_, w.mk_start_snd_mem_edges hw.not_nil⟩
  have hH : H.edgeFinset = G.edgeFinset \ C := edgeFinset_deleteEdges C
  have hlt : H.edgeFinset.card < G.edgeFinset.card := by
    rw [hH]; exact Finset.card_lt_card (Finset.sdiff_ssubset hsub hC)
  obtain ⟨m, hm, p, hp, ht, he⟩ := exact_words H hins hforest
  have hcov : (w.edges : Multiset _) + edgeSum p = G.edgeFinset.val := by
    change C.val + edgeSum p = _
    rw [he, hH, Finset.sdiff_val, add_tsub_cancel_of_le (Finset.val_le_iff.mpr hsub)]
  obtain ⟨q, hq, heq, htq⟩ := insert_walk_at (hins m) w p hp (hcov ▸ G.edgeFinset.nodup)
    (fun x ↦ Multiset.mem_add.mpr (Or.inl (ht x).1))
  exact ⟨m, hm, q, hq, by rw [add_right_cancel htq]; exact ht, heq.trans hcov⟩
termination_by G.edgeFinset.card
decreasing_by exact hlt

open scoped Classical in
/-- Exact multiset partition for a graph on the full vertex type. Discarding words without
edges preserves the edge sum and can only decrease the endpoint counts. -/
theorem exact_paths_of_insertAt_and_forest [Fintype V] (G : SimpleGraph V)
    (hins : ∀ m, CanInsertAt (Fin m) V) (hforest : ForestWords V) :
    ∃ n ≤ Fintype.card V, ∃ p : Fin n → EGPath.Path G,
      (∀ x, (∑ i, ({(p i).x, (p i).y} : Multiset V)).count x ≤ 2) ∧
      (∑ i, ((p i).w.edges : Multiset (Sym2 V))) = G.edgeFinset.val := by
  classical
  obtain ⟨m, hm, p, hp, ht, he⟩ := exact_words G hins hforest
  have hG (i : Fin m) (e : Sym2 V) (h : e ∈ edgeBag (p i)) : e ∈ G.edgeSet := by
    apply mem_edgeFinset.mp
    change e ∈ G.edgeFinset.val
    rw [← he]
    exact Multiset.mem_sum.mpr ⟨i, Finset.mem_univ _, h⟩
  let A := Finset.univ.filter fun i ↦ edgeBag (p i) ≠ 0
  choose P heP htP using fun i : A ↦
    realize_word G (p i) (hp i) (hG i) (Finset.mem_filter.mp i.property).2
  let f := (Fintype.equivFin A).symm
  have hA : Fintype.card A ≤ m := by simpa using A.card_le_univ
  refine ⟨Fintype.card A, hA.trans hm, fun i ↦ P (f i), ?_, ?_⟩
  · have hle : (∑ i, ({(P (f i)).x, (P (f i)).y} : Multiset V)) ≤ endSum p := calc
      _ = ∑ j : A, endBag (p j) := Fintype.sum_equiv f _ _ (fun i ↦ htP (f i))
      _ = ∑ j ∈ A, endBag (p j) := Finset.sum_coe_sort A (fun j ↦ endBag (p j))
      _ ≤ endSum p := Finset.sum_le_sum_of_subset (Finset.subset_univ A)
    exact fun x ↦ (Multiset.count_le_of_le x hle).trans (ht x).2
  · calc
      _ = ∑ j : A, edgeBag (p j) := Fintype.sum_equiv f _ _ (fun i ↦ heP (f i))
      _ = ∑ j ∈ A, edgeBag (p j) := Finset.sum_coe_sort A (fun j ↦ edgeBag (p j))
      _ = edgeSum p := Finset.sum_filter_ne_zero _
      _ = G.edgeFinset.val := he

open scoped Classical in
private theorem endpoint_card_le_count {I : Type*} [Fintype I] (x y : I → V) (v : V) :
    (Finset.univ.filter (fun i ↦ x i = v ∨ y i = v)).card ≤
      (∑ i, ({x i, y i} : Multiset V)).count v := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Multiset.count_sum']
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h
  · exact Multiset.count_pos.mpr (by rcases h with h | h <;> simp [h])
  · exact Nat.zero_le _

/-- Apply the exact partition on the induced graph, then forget the subtype in each walk. -/
theorem fewPaths_of_insertAt_and_forest
    (hins : ∀ {V : Type u} [Fintype V] (m : ℕ), CanInsertAt (Fin m) V)
    (hforest : ∀ {V : Type u} [Fintype V], ForestWords V) : EGApprox.FewPaths.{u} := by
  classical
  intro V _ G S
  let H := G.induce (S : Set V)
  let f : H ↪g G := Embedding.induce (S : Set V)
  obtain ⟨m, hm, p, ht, he⟩ := exact_paths_of_insertAt_and_forest H (hins (V := ↥S)) hforest
  let q (i : Fin m) : EGApprox.ClientPath G :=
    ⟨(p i).x.val, (p i).y.val, (p i).w.map f.toHom, (p i).isPath.map f.injective,
      fun h ↦ (p i).ne (Subtype.ext h)⟩
  refine ⟨m, q, by simpa using hm, ?_, ?_, ?_, ?_⟩
  · intro i v hv
    change v ∈ ((p i).w.map f.toHom).support.toFinset at hv
    rw [List.mem_toFinset, Walk.support_map] at hv
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
    exact z.property
  · have hn : (Finset.univ.val.bind (fun i : Fin m ↦ ((p i).w.edges : Multiset (Sym2 ↥S)))).Nodup := by
      change (∑ i, ((p i).w.edges : Multiset (Sym2 ↥S))).Nodup
      rw [he]
      exact H.edgeFinset.nodup
    intro i _ j _ hij
    change Disjoint ((p i).w.map f.toHom).edges.toFinset ((p j).w.map f.toHom).edges.toFinset
    rw [Walk.edges_map, Walk.edges_map, List.disjoint_toFinset_iff_disjoint]
    apply List.disjoint_map (Sym2.map.injective f.injective)
    apply (Multiset.coe_disjoint _ _).mp
    exact (Multiset.nodup_bind.mp hn).2.forall (Finset.mem_univ i) (Finset.mem_univ j) hij
  · intro x hx y hy hxy
    let a : ↥S := ⟨x, hx⟩
    let b : ↥S := ⟨y, hy⟩
    have hab : s(a,b) ∈ ∑ i, ((p i).w.edges : Multiset (Sym2 ↥S)) := by
      rw [he]
      exact (mem_edgeFinset (G := H)).mpr hxy
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hab
    refine ⟨i, ?_⟩
    change s(x,y) ∈ ((p i).w.map f.toHom).edges
    rw [Walk.edges_map]
    exact List.mem_map.mpr ⟨s(a,b), hi, rfl⟩
  · intro v
    change (Finset.univ.filter (fun i ↦ (p i).x.val = v ∨ (p i).y.val = v)).card ≤ 2
    by_cases hv : v ∈ S
    · let z : ↥S := ⟨v, hv⟩
      simpa only [Subtype.ext_iff] using
        (endpoint_card_le_count (fun i ↦ (p i).x) (fun i ↦ (p i).y) z).trans (ht z)
    · have hempty : Finset.univ.filter (fun i ↦ (p i).x.val = v ∨ (p i).y.val = v) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i _ hi
        exact hi.elim (fun h ↦ hv (h ▸ (p i).x.property)) (fun h ↦ hv (h ▸ (p i).y.property))
      simp [hempty]

end EGPath
