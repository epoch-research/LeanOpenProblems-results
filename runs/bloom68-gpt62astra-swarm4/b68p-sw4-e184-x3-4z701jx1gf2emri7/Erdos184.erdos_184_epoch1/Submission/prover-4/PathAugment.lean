import Submission.PathState

/-! # Inserting an edge by moving a designated path head -/

namespace E184

private theorem augment_fam_perm {v : Nodes} {e : Edges} {ps ts : List (List ℕ)}
    (h : ps.Perm ts) (hf : PathFam v e ps) : PathFam v e ts := by
  have he := h.map pedges
  refine ⟨⟨hf.1.1.perm he (fun hd => hd.symm), ?_⟩, fun p hp => hf.2 p (h.mem_iff.mpr hp)⟩
  rw [← hf.1.2]
  ext b
  simp only [mem_union_iff]
  exact ⟨fun ⟨f, hf, hb⟩ => ⟨f, he.mem_iff.mpr hf, hb⟩,
         fun ⟨f, hf, hb⟩ => ⟨f, he.mem_iff.mp hf, hb⟩⟩

/-- Split off the first word, expressing disjointness against the union of the others. -/
private theorem augment_fam_cons {v : Nodes} {e u : Edges} {p : List ℕ} {rs : List (List ℕ)}
    (hu : Union (rs.map pedges) = u) :
    PathFam v e (p :: rs) ↔
      (p.Nodup ∧ p ≠ [] ∧ ∀ a ∈ p, a ∈ v) ∧ PathFam v u rs ∧
        Disjoint (pedges p) u ∧ pedges p ∪ u = e := by
  subst u
  constructor
  · rintro ⟨⟨hw, he⟩, hwords⟩
    obtain ⟨hd, hw'⟩ := List.pairwise_cons.mp hw
    refine ⟨hwords p (.head _), ⟨⟨hw', rfl⟩, fun q hq => hwords q (.tail _ hq)⟩,
      Finset.disjoint_left.mpr ?_, he⟩
    intro b hp hr
    obtain ⟨f, hf, hb⟩ := mem_union_iff.mp hr
    exact Finset.disjoint_left.mp (hd f hf) hp hb
  · rintro ⟨hp, ⟨⟨hw, _⟩, hwords⟩, hd, he⟩
    refine ⟨⟨List.pairwise_cons.mpr ⟨?_, hw⟩, he⟩, ?_⟩
    · intro f hf
      exact Finset.disjoint_left.mpr fun _ hb hbf =>
        Finset.disjoint_left.mp hd hb (mem_union_iff.mpr ⟨f, hf, hbf⟩)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact hwords q hq

/-- Reduce head movement to the local rotation of a single blocked path. -/
theorem pathMove_of_pathRotate (rotate : PathRotate) : PathMove := by
  classical
  intro v e ps x z hf hx hxz hmiss hrep
  induction hn : ps.length using Nat.strong_induction_on generalizing ps e z with
  | h n ih =>
    obtain ⟨p, hp, hpz⟩ : ∃ p ∈ ps, p.head? = some z :=
      List.mem_map.mp (List.count_pos_iff.mp (hrep z (.inl rfl)))
    let rs := ps.erase p
    let u := Union (rs.map pedges)
    have hperm : ps.Perm (p :: rs) := List.perm_cons_erase hp
    obtain ⟨⟨hnd, hne, hvp⟩, hfr, hd, he⟩ :=
      (augment_fam_cons (u := u) rfl).mp (augment_fam_perm hperm hf)
    have hlen : rs.length + 1 = n := hperm.length_eq.symm.trans hn
    have hheads (a : ℕ) : hload ps a = hload rs a + (if z = a then 1 else 0) := by
      calc
        hload ps a = hload (p :: rs) a := (hperm.map List.head?).count_eq _
        _ = _ := by simp [hpz]
    have htails (a : ℕ) : tload ps a = tload (p :: rs) a :=
      (hperm.map List.getLast?).count_eq _
    have hpe : pedges p ⊆ e := he ▸ Finset.subset_union_left
    have hue : u ⊆ e := he ▸ Finset.subset_union_right
    have hmissp : s(x,z) ∉ pedges p := fun hb => hmiss (hpe hb)
    have hmissu : s(x,z) ∉ u := fun hb => hmiss (hue hb)
    by_cases hfree : x ∉ p
    · -- The path can be extended without repeating a vertex.
      have hedge : pedges (x :: p) = insert s(x,z) (pedges p) := by
        cases p with
        | nil => cases hpz
        | cons b r => cases hpz; exact pedges_cons_cons ..
      refine ⟨(x :: p) :: rs, (augment_fam_cons hfr.1.2).mpr ?_, hlen, ?_, ?_⟩
      · refine ⟨⟨List.nodup_cons.mpr ⟨hfree, hnd⟩, List.cons_ne_nil x p, ?_⟩, hfr, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hx
          · exact hvp a ha
        · rw [hedge, Finset.disjoint_insert_left]
          exact ⟨hmissu, hd⟩
        · rw [hedge, Finset.insert_union, he]
      · intro a
        rw [hheads a, hload_cons]
        simp only [List.head?_cons, Option.some.injEq]
        omega
      · intro a
        simp only [htails a, tload_cons, List.getLast?_cons_of_ne_nil hne]
    · -- Rotate the blocked path, leaving the edge xw for the smaller family.
      obtain ⟨q, w, hqp, hqw, hlast, hwx, _, hxwp, heq⟩ :=
        rotate hnd hpz (not_not.mp hfree) hxz hmissp
      have hxwu : s(x,w) ∉ u := Finset.disjoint_left.mp hd hxwp
      have hrep' : ∀ y, y = w ∨ s(x,y) ∈ u → 0 < hload rs y := by
        intro y hy
        have hxy : s(x,y) ∈ e := by
          rcases hy with rfl | hy
          · exact hpe hxwp
          · exact hue hy
        have hzy : z ≠ y := by
          intro h
          exact hmiss (h ▸ hxy)
        simpa only [hheads y, if_neg hzy, Nat.add_zero] using hrep y (.inr hxy)
      obtain ⟨ts, hft, htslen, hth, htt⟩ :=
        ih rs.length (by omega) hfr hwx.symm hxwu hrep' rfl
      refine ⟨q :: ts, (augment_fam_cons hft.1.2).mpr ?_, ?_, ?_, ?_⟩
      · refine ⟨⟨hqp.nodup_iff.mpr hnd, ?_, fun a ha => hvp a (hqp.mem_iff.mp ha)⟩,
          hft, ?_, ?_⟩
        · intro h
          simp [h] at hqw
        · rw [heq, Finset.disjoint_insert_left]
          refine ⟨?_, (Finset.disjoint_insert_erase hxwu).mpr hd⟩
          intro hb
          rcases Finset.mem_insert.mp hb with h | h
          · apply hmissp
            rwa [h]
          · exact hmissu h
        · rw [heq, Finset.insert_union, Finset.union_insert, ← Finset.insert_union s(x,w),
            Finset.insert_erase hxwp, he]
      · simpa only [List.length_cons, htslen] using hlen
      · intro a
        have := hth a
        rw [hheads a, hload_cons, hqw]
        simp only [Option.some.injEq]
        omega
      · intro a
        simp only [htails a, tload_cons, hlast, htt a]

end E184
