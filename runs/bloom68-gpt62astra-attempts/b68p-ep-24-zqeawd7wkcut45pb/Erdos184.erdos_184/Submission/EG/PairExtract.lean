import Submission.EG.PairRows

/-! Combine the rows and charge occurrences to their distinct crossing edges. -/
namespace EG.Pairing

/-- The two ends are in `R` (eventually the regular part of a core), and each row
uses a different middle in `L`. Deleting all selected edges leaves at most one
regular neighbor per middle. -/
structure Selection (F : Edges) (L R : VSet) (I : Finset Triple) : Prop where
  middle : ∀ t ∈ I, t.x ∈ L
  contact : ∀ t ∈ I, ∀ v ∈ ports t, v ∈ nbr F t.x R
  distinct : ∀ t ∈ I, t.a ≠ t.b
  separate : (I : Set Triple).PairwiseDisjoint Triple.edges
  leftover : ∀ x ∈ L, (nbr (F \ I.biUnion Triple.edges) x R).card ≤ 1

theorem extract (F : Edges) (L R : VSet) (hd : Disjoint L R) :
    ∃ I, Selection F L R I := by
  classical
  choose J hJ using fun x => exists_row x (nbr F x R)
  let I := L.biUnion J
  have where_of {t : Triple} (ht : t ∈ I) : t.x ∈ L ∧ t ∈ J t.x := by
    obtain ⟨x, hx, h⟩ := Finset.mem_biUnion.mp ht
    rw [(hJ x).valid t h |>.1]
    exact ⟨hx, h⟩
  have contact (t : Triple) (ht : t ∈ I) (v : ℕ) (hp : v ∈ ports t) :=
    (hJ t.x).port_mem (where_of ht).2 hp
  refine ⟨I, fun _ ht => (where_of ht).1, contact,
    fun t ht => ((hJ t.x).valid t (where_of ht).2).2.2.2, ?_, ?_⟩
  · intro t ht u hu hne
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨v, hv, hev⟩ := edge_port he
    obtain ⟨w, hw, hew⟩ := edge_port hf
    rcases Sym2.eq_iff.mp (hev.symm.trans hew) with ⟨hx, rfl⟩ | ⟨hx, _⟩
    · have huJ : u ∈ J t.x := hx ▸ (where_of hu).2
      exact Finset.disjoint_left.mp ((hJ t.x).separate (where_of ht).2 huJ hne) hv hw
    · exact Finset.disjoint_left.mp hd (where_of ht).1 (hx ▸ (Finset.mem_filter.mp (contact u hu w hw)).1)
  · intro x hx
    obtain ⟨S, hS, hsp⟩ := (hJ x).spare
    apply le_trans (Finset.card_le_card (t := S) ?_) hS
    intro v hv
    obtain ⟨hvR, he⟩ := Finset.mem_filter.mp hv
    obtain ⟨heF, hn⟩ := Finset.mem_sdiff.mp he
    rcases hsp v (Finset.mem_filter.mpr ⟨hvR, heF⟩) with hs | ⟨t, ht, hp⟩
    · exact hs
    · apply False.elim (hn ?_)
      refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_biUnion.mpr ⟨x, hx, ht⟩, ?_⟩
      simpa only [((hJ x).valid t ht).1] using port_edge hp

variable {F : Edges} {L R : VSet} {I : Finset Triple}

theorem Selection.edges_sub (sel : Selection F L R I) : I.biUnion Triple.edges ⊆ F := by
  apply Finset.biUnion_subset.mpr
  intro t ht e he
  obtain ⟨v, hp, rfl⟩ := edge_port he
  exact (Finset.mem_filter.mp (sel.contact t ht v hp)).2

private theorem Selection.eq_of_edge (sel : Selection F L R I) {t u : Triple}
    (ht : t ∈ I) (hu : u ∈ I) {e : Edge} (he : e ∈ t.edges) (hf : e ∈ u.edges) : t = u := by
  by_contra hn
  exact Finset.disjoint_left.mp (sel.separate ht hu hn) he hf

theorem Selection.card (sel : Selection F L R I) : I.card ≤ F.card := by
  apply Finset.card_le_card_of_injOn (fun t : Triple => s(t.x,t.a))
  · intro t ht
    exact (Finset.mem_filter.mp (sel.contact t ht t.a (by simp))).2
  · intro t ht u hu he
    apply sel.eq_of_edge ht hu (port_edge (show t.a ∈ ports t by simp))
    change s(t.x,t.a) = s(u.x,u.a) at he
    rw [he]
    exact port_edge (by simp)

/-- At a fixed terminal the middle determines the incident original edge, hence
also determines the triple. Irregular ports have zero occurrences. -/
theorem Selection.port_load (sel : Selection F L R I) {D : ℕ}
    (deg : ∀ v ∈ R, (nbr F v L).card ≤ D) (v : ℕ) :
    (I.filter fun t => v ∈ ports t).card ≤ D := by
  by_cases hR : v ∈ R
  · apply le_trans ?_ (deg v hR)
    apply Finset.card_le_card_of_injOn Triple.x
    · intro t ht
      obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨sel.middle t ht, ?_⟩
      rw [Sym2.eq_swap (a := v) (b := t.x)]
      exact (Finset.mem_filter.mp (sel.contact t ht v hp)).2
    · intro t ht u hu hx
      obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ht
      obtain ⟨hu, hq⟩ := Finset.mem_filter.mp hu
      apply sel.eq_of_edge ht hu (port_edge hp)
      rw [hx]
      exact port_edge hq
  · have hempty : (I.filter fun t => v ∈ ports t) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun t ht hp => hR (Finset.mem_filter.mp (sel.contact t ht v hp)).1
    rw [hempty]
    simp

/-- At a fixed middle we can charge each pair to just its first neighbor. -/
theorem Selection.middle_load (sel : Selection F L R I) {B : VSet} (hRB : R ⊆ B) (x : ℕ) :
    (I.filter fun t => t.x = x).card ≤ (nbr F x B).card := by
  apply Finset.card_le_card_of_injOn Triple.a
  · intro t ht
    obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
    obtain ⟨ha, he⟩ := Finset.mem_filter.mp (sel.contact t ht t.a (by simp))
    exact Finset.mem_filter.mpr ⟨hRB ha, hx ▸ he⟩
  · intro t ht u hu ha
    obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
    obtain ⟨hu, hy⟩ := Finset.mem_filter.mp hu
    apply sel.eq_of_edge ht hu (port_edge (show t.a ∈ ports t by simp))
    rw [hx.trans hy.symm, ha]
    exact port_edge (by simp)

theorem Selection.regular (sel : Selection F L R I) {t : Triple} (ht : t ∈ I) {v : ℕ}
    (hp : v ∈ ports t) : v ∈ R := (Finset.mem_filter.mp (sel.contact t ht v hp)).1

private theorem mem_verts {v : ℕ} {t : Triple} : v ∈ t.verts ↔ v ∈ ports t ∨ v = t.x := by
  simp only [Triple.verts, Finset.mem_insert, Finset.mem_singleton, mem_ports]
  tauto

/-- Overlaps respect the bipartition: port with port, or middle with middle. -/
private theorem Selection.overlap (sel : Selection F L R I) (hd : Disjoint L R) {t u : Triple}
    (ht : t ∈ I) (hu : u ∈ I) (hit : ¬ Disjoint t.verts u.verts) :
    (t.a ∈ ports u ∨ t.b ∈ ports u) ∨ u.x = t.x := by
  obtain ⟨v, hvt, hvu⟩ := Finset.not_disjoint_iff.mp hit
  rcases mem_verts.mp hvt with hp | rfl
  · rcases mem_verts.mp hvu with hq | rfl
    · rcases mem_ports.mp hp with rfl | rfl
      · exact .inl (.inl hq)
      · exact .inl (.inr hq)
    · exact (Finset.disjoint_left.mp hd (sel.middle u hu) (sel.regular ht hp)).elim
  · rcases mem_verts.mp hvu with hq | hx
    · exact (Finset.disjoint_left.mp hd (sel.middle t ht) (sel.regular hu hq)).elim
    · exact .inr hx.symm

theorem Selection.conflicts (sel : Selection F L R I) {B : VSet} (hRB : R ⊆ B) (hd : Disjoint L R)
    {D mid : ℕ} (reg : ∀ v ∈ R, (nbr F v L).card ≤ D) (out : ∀ x ∈ L, (nbr F x B).card ≤ mid)
    (t : Triple) (ht : t ∈ I) : (I.filter fun u => ¬ Disjoint t.verts u.verts).card ≤ 2 * D + mid := by
  let A := I.filter fun u => t.a ∈ ports u
  let B' := I.filter fun u => t.b ∈ ports u
  let X := I.filter fun u => u.x = t.x
  have sub : (I.filter fun u => ¬ Disjoint t.verts u.verts) ⊆ (A ∪ B') ∪ X := by
    intro u hu
    obtain ⟨hu, hit⟩ := Finset.mem_filter.mp hu
    rcases sel.overlap hd ht hu hit with (ha | hb) | hx
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, ha⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hb⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hx⟩)
  have hA : A.card ≤ D := sel.port_load reg t.a
  have hB : B'.card ≤ D := sel.port_load reg t.b
  have hX : X.card ≤ mid := (sel.middle_load hRB t.x).trans (out t.x (sel.middle t ht))
  have hU := Finset.card_union_le A B'
  have hV := Finset.card_union_le (A ∪ B') X
  have := Finset.card_le_card sub
  omega

end EG.Pairing
