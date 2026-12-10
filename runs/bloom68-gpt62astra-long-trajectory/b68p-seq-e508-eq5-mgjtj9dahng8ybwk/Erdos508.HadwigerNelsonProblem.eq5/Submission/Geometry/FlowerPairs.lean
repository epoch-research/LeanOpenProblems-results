import Submission.Geometry.FlowerFeet

/-! # Alternating omissions on the six child rims -/

namespace Erdos508.Geometry.Flower

variable {C : Cover} {x : ℂ} {u : Circle}

/-- An exterior bit at a given offset of a triple repeats two sixths later. -/
private theorem exterior_repeats (hb : C.BinaryLaw) (ht : C.TripleRims) {y : ℂ}
    (hcard : (C.L y).card = 3) (v : Circle) :
    ∃ d ∈ (C.L y)ᶜ, Hit C y v d ∧ Hit C y (v * hex 2) d := by
  obtain ⟨a,b,hab,he⟩ := exterior_pair hcard
  have hp := ht hab he
  rw [he]
  rcases hp v with ha | hb'
  · exact ⟨a, by simp, ha, (period hb hab hp v).mp ha⟩
  · exact ⟨b, by simp, hb', (period hb hab.symm hp.symm v).mp hb'⟩

/-- The two neighbor directions, viewed from petal `i`, differ by a third
of a turn. One and the same exterior bit therefore belongs to both neighbor
lists. Since it cannot be either parent bit, it is their unique third name. -/
private theorem neighbor_omissions (hb : C.BinaryLaw) (ht : C.TripleRims) {a b : Fin 5}
    {c : Fin 6 → Fin 5} (hlist : ∀ i, C.L (foot x u i) = {a,b,c i})
    (hcard : ∀ i, (C.L (foot x u i)).card = 3) (i : Fin 6) :
    c (i+5) = c (i+1) ∧ c i ≠ c (i+1) := by
  obtain ⟨d, hd, hn, hp⟩ := exterior_repeats hb ht (hcard i) (dir u (i+2))
  have rot : dir u (i+2) * hex 2 = dir u (i+4) := by rw [← dir_add, add_assoc]; rfl
  change d ∈ C.L (foot x u i + (dir u (i+2) : ℂ)) at hn
  change d ∈ C.L (foot x u i + ((dir u (i+2) * hex 2 : Circle) : ℂ)) at hp
  rw [foot_next, hlist] at hn
  rw [rot, foot_prev, hlist] at hp
  simp only [hlist, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  have en : d = c (i+1) := by simpa only [Finset.mem_insert, Finset.mem_singleton,
    hd.1, hd.2.1, false_or] using hn
  have ep : d = c (i+5) := by simpa only [Finset.mem_insert, Finset.mem_singleton,
    hd.1, hd.2.1, false_or] using hp
  exact ⟨ep.symm.trans en, en ▸ Ne.symm hd.2.2⟩

/-- All six exterior pairs have a common name `e`; the other name is the
third name of the next petal. In particular rims 0 and 2 have the same pair. -/
theorem child_pairs (hs : C.Shadows) (hb : C.BinaryLaw) (ht : C.TripleRims)
    (hcap : ∀ y, (C.L y).card ≤ 3) (h : C.FlipsAt x u) :
    ∃ (e : Fin 5) (d : Fin 6 → Fin 5),
      (∀ i, e ≠ d i ∧ (C.L (foot x u i))ᶜ = {e, d i}) ∧ d 0 = d 2 := by
  obtain ⟨a,b,hab,c,hc⟩ := foot_lists hs hb ht hcap h
  have hcard (i : Fin 6) : (C.L (foot x u i)).card = 3 := by
    rw [(hc i).2.2]; simp [hab, (hc i).1.symm, (hc i).2.1.symm]
  have hadj := neighbor_omissions hb ht (fun i => (hc i).2.2) hcard
  have htwo (i : Fin 6) : c (i+2) = c i := by
    simpa only [add_assoc, show (1:Fin 6)+5=0 by decide, show (1:Fin 6)+1=2 by decide, add_zero] using (hadj (i+1)).1.symm
  have hpar (i : Fin 6) : c i = c 0 ∨ c i = c 1 := by
    fin_cases i
    · exact .inl rfl
    · exact .inr rfl
    · exact .inl (htwo 0)
    · exact .inr (htwo 1)
    · exact .inl ((htwo 2).trans (htwo 0))
    · exact .inr ((htwo 3).trans (htwo 1))
  have hsmall : ({a,b,c 0,c 1} : Mask).card < (Finset.univ : Mask).card :=
    lt_of_le_of_lt Finset.card_le_four (by decide)
  obtain ⟨e, _, he⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
  have hec (i : Fin 6) : e ≠ c i := by
    rcases hpar i with h | h
    · rw [h]; exact he.2.2.1
    · rw [h]; exact he.2.2.2
  refine ⟨e, fun i => c (i+1), fun i => ⟨hec (i+1), ?_⟩, (htwo 1).symm⟩
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · refine Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)
    · simpa only [(hc i).2.2, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        using And.intro he.1 (And.intro he.2.1 (hec i))
    · simpa only [(hc i).2.2, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        using And.intro (hc (i+1)).1 (And.intro (hc (i+1)).2.1 (hadj i).2.symm)
  · simp [Finset.card_compl, Fintype.card_fin, hcard i, hec (i+1)]

end Erdos508.Geometry.Flower
