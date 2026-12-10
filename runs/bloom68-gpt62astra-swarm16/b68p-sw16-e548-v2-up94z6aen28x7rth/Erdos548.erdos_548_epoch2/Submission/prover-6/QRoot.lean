import Submission.QueueDefs

/-! ## Ordering a finite tree arborescently away from a specified root -/

namespace Queue548
open SimpleGraph
open scoped Classical
universe u
variable {A : Type u} [Fintype A] {T : SimpleGraph A}

private theorem exists_depth_list (r : A) (depth : A → ℕ) :
    ∃ (l : List A), l.Nodup ∧ (∀ x : A, x ∈ l ↔ x ≠ r) ∧
      ∀ x ∈ l, ∀ y ∈ l, depth x < depth y → l.idxOf x < l.idxOf y := by
  let le (x y : A) := decide (depth x ≤ depth y)
  let L := (Finset.univ.erase r).toList
  let l := L.mergeSort le
  have hp : l.Perm L := List.mergeSort_perm _ _
  have hs : l.Pairwise (fun x y => depth x ≤ depth y) := by
    have h1 : ∀ a b c, le a b = true → le b c = true → le a c = true := by
      simp only [le, decide_eq_true_eq]; exact fun _ _ _ => le_trans
    have h2 : ∀ a b, (le a b || le b a) = true := by simp [le, le_total]
    simpa [l, le] using List.pairwise_mergeSort h1 h2 L
  refine ⟨l, hp.nodup_iff.mpr (Finset.nodup_toList _), fun x ↦ ?_, ?_⟩
  · simp [hp.mem_iff, L]
  · intro x hx y hy hd
    have hxi := List.idxOf_lt_length_iff.mpr hx
    have hyi := List.idxOf_lt_length_iff.mpr hy
    by_contra! h
    rcases h.eq_or_lt with he | he
    · have hxy := calc
        y = l[l.idxOf y] := (List.getElem_idxOf hyi).symm
        _ = l[l.idxOf x] := by simp [he]
        _ = x := List.getElem_idxOf hxi
      rw [hxy] at hd
      exact (Nat.lt_irrefl _ hd).elim
    · have := (List.pairwise_iff_getElem.mp hs) _ _ hyi hxi he
      simp only [List.getElem_idxOf] at this
      omega

private theorem covers_edges (ht : T.IsTree) (r : A) (dad : A → A)
    (hp : ∀ z : A, z ≠ r → T.Adj (dad z) z ∧ T.dist r (dad z) < T.dist r z) :
    ∀ x y : A, T.Adj x y → (x ≠ r ∧ dad x = y) ∨ (y ≠ r ∧ dad y = x) := by
  let E (z : {z : A // z ≠ r}) : T.edgeSet := ⟨s(dad z, (z:A)), (hp z z.property).1⟩
  have hi : Function.Injective E := by
    intro x y h
    have eqv := congrArg Subtype.val h
    change s(dad (x:A), (x:A)) = s(dad (y:A), (y:A)) at eqv
    rcases Sym2.eq_iff.mp eqv with ⟨_, hxy⟩ | ⟨h1, h2⟩
    · exact Subtype.ext hxy
    · have hx := (hp x.val x.property).2
      have hy := (hp y.val y.property).2
      rw [h1] at hx
      rw [← h2] at hy
      omega
  have hc : Fintype.card {z : A // z ≠ r} = Fintype.card T.edgeSet := by
    have h := ht.card_edgeFinset
    rw [Fintype.card_subtype_compl (fun z : A ↦ z = r), Fintype.card_subtype_eq]
    rw [T.card_edgeSet]; omega
  have hs := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,hc⟩).surjective
  intro x y hxy
  obtain ⟨z, hz⟩ := hs (⟨s(x,y),hxy⟩ : T.edgeSet)
  have eqv := congrArg Subtype.val hz
  change s(dad (z:A), (z:A)) = s(x,y) at eqv
  rcases Sym2.eq_iff.mp eqv with ⟨hz1, hz2⟩ | ⟨hz1,hz2⟩
  · exact Or.inr (hz2 ▸ And.intro z.property hz1)
  · exact Or.inl (hz2 ▸ And.intro z.property hz1)

theorem rooting_exists (ht : T.IsTree) (r : A) (h2 : 2 ≤ Fintype.card A) :
    Nonempty (Rooting T r) := by
  have inst : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp h2
  have hd : ∀ z : A, z ≠ r → ∃ p : A, T.Adj p z ∧ T.dist r p < T.dist r z := by
    intro z hz
    obtain ⟨w, hw⟩ := ht.connected.exists_walk_length_eq_dist r z
    have hn := w.not_nil_of_ne hz.symm
    refine ⟨w.penultimate, w.adj_penultimate hn, ?_⟩
    have hh := SimpleGraph.dist_le w.dropLast
    have hh' := w.length_dropLast_add_one hn
    omega
  let dad (z : A) := if h : z ≠ r then (hd z h).choose else r
  have hp (z : A) (h : z ≠ r) : T.Adj (dad z) z ∧ T.dist r (dad z) < T.dist r z := by
    simpa [dad, h] using (hd z h).choose_spec
  have hedge := covers_edges ht r dad hp
  obtain ⟨l, hn, hm, ho⟩ := exists_depth_list r (T.dist r)
  refine ⟨{ dad := dad, kids := l, nodup := hn, mem_kids := hm, edge := fun z h ↦ (hp z h).1,
            earlier := ?_, card_children := ?_ }⟩
  · intro z h
    by_cases hr : dad z = r
    · exact Or.inl hr
    · exact Or.inr (ho _ ((hm _).mpr hr) _ ((hm _).mpr h) (hp z h).2)
  · intro p
    change Nat.card ↑{z : A | z ≠ r ∧ dad z = p} = _
    rw [Nat.card_coe_set_eq, slots]
    by_cases hr : p = r
    · subst p
      have he : {z : A | z ≠ r ∧ dad z = r} = T.neighborSet r := by
        ext z; change (z ≠ r ∧ dad z = r) ↔ T.Adj r z
        constructor
        · rintro ⟨hz, hz'⟩; simpa [← hz'] using (hp z hz).1
        · intro h; rcases hedge r z h with h'|h'; · exact (h'.1 rfl).elim
          exact h'
      have hpos : 0 < (T.neighborSet r).ncard := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, T.card_neighborSet_eq_degree]
        exact ht.preconnected.degree_pos_of_nontrivial r
      simp [he]; omega
    · have hu : {z : A | z ≠ r ∧ dad z = p} = T.neighborSet p \ {dad p} := by
        ext z; change (z ≠ r ∧ dad z = p) ↔ T.Adj p z ∧ z ∉ ({dad p} : Set A)
        simp only [Set.mem_singleton_iff]
        constructor
        · rintro ⟨hz, hz'⟩
          refine ⟨hz' ▸ (hp z hz).1, fun h => ?_⟩
          have h1 := (hp p hr).2
          have h2 := (hp z hz).2
          rw [hz'] at h2
          rw [← h] at h1
          omega
        · rintro ⟨h, hz⟩
          rcases hedge p z h with h'|h'
          · exact (hz h'.2.symm).elim
          · exact h'
      rw [hu, Set.ncard_sdiff_singleton_of_mem (s:=T.neighborSet p) (a:=dad p) (hp p hr).1.symm]
      simp [hr]

end Queue548
