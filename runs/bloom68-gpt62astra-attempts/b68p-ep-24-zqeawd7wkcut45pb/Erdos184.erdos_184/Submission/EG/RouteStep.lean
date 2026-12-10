import Submission.EG.RouteState

/-! # The one-request extension

Keep both current ends, even when hot. Protect *all* other ends of this
packet, and the entire vertex sets of its earlier links. These two exclusions
really miss the current ends, by terminal separation and prior reservations.
-/
namespace EG.Route

variable {ι : Type*} {q : ι → Request} {E : Edges} {S : VSet} {h : ℝ} {s m D b B ℓ : ℕ}
  {I : Finset ι} {p : ι → List ℕ} {i : ι} {l : List ℕ}

/-- Certificate for one new link, relative to the *actual* edges already used. -/
structure Fresh (q : ι → Request) (E : Edges) (S : VSet) (h : ℝ) (ℓ : ℕ)
    (I : Finset ι) (p : ι → List ℕ) (i : ι) (l : List ℕ) : Prop where
  fits : Fits q (E \ usedEdges I p) S ℓ i l
  previous : ∀ j ∈ I, (q i).packet = (q j).packet → Disjoint l.toFinset (p j).toFinset
  cool : ∀ v ∈ l.toFinset, v ∉ (q i).ends → ((nbr (usedEdges I p) v S).card : ℝ) < h/8

/-- Find the next link without changing any previous link. -/
theorem State.next [Fintype ι] (st : State q E S h ℓ I p) (he : Expands E S h) (hs : S.card ≤ s)
    (bd : Budget h s m D b B ℓ) (dem : Demand q S m D b B) (hi : i ∉ I) :
    ∃ l, Fresh q E S h ℓ I p i l := by
  classical
  let U := usedEdges I p
  let H := hot U S (h/8)
  let A := (H ∪ (q i).extra) \ (q i).ends
  let J := packetMembers q Finset.univ (q i).packet
  let K := packetMembers q I (q i).packet
  let O := (J.erase i).biUnion fun j => (q j).ends
  let P := K.biUnion fun j => (p j).toFinset
  let ban := (A ∪ O) ∪ P
  -- Sum the sizes of the four exclusion lists; overlaps do not matter.
  have ha : A.card ≤ H.card + (q i).extra.card :=
    (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_union_le ..)
  have ho : O.card ≤ 2*b := calc
    _ ≤ (J.erase i).card * 2 := Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => Finset.card_le_two
    _ ≤ b * 2 := Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.erase_subset ..)).trans (dem.packet_size _))
    _ = _ := Nat.mul_comm ..
  have hk : K ⊆ J := Finset.filter_subset_filter _ (Finset.subset_univ I)
  have hp : P.card ≤ b*(ℓ+1) := calc
    _ ≤ K.card * (ℓ+1) := by
      apply Finset.card_biUnion_le_card_mul
      intro j hj
      have hf := st.fits j (Finset.mem_filter.mp hj).1
      exact (List.toFinset_card_le (l := p j)).trans (hf.path.length_eq ▸ Nat.add_le_add_right hf.length 1)
    _ ≤ _ := Nat.mul_le_mul_right _ ((Finset.card_le_card hk).trans (dem.packet_size _))
  have hcount : ban.card ≤ H.card + (q i).extra.card + 2*b + b*(ℓ+1) := calc
    _ ≤ (A ∪ O).card + P.card := Finset.card_union_le ..
    _ ≤ _ := Nat.add_le_add ((Finset.card_union_le A O).trans (Nat.add_le_add ha ho)) hp
  have hban : (ban.card : ℝ) ≤ h/4 := by
    have hc : (ban.card : ℝ) ≤ H.card + (q i).extra.card + 2*(b : ℝ) + (b : ℝ)*(ℓ+1) := by exact_mod_cast hcount
    have hhot : (H.card : ℝ) ≤ 2 * (m : ℝ) * ℓ / (h/8) := st.card_hot bd.pos dem.count
    have hex : ((q i).extra.card : ℝ) ≤ B := by exact_mod_cast dem.extra_size i
    linarith only [hc, hhot, hex, bd.bans]
  have keep {v} (hv : v ∈ (q i).ends) : v ∈ S \ ban := by
    refine Finset.mem_sdiff.mpr ⟨dem.ends i hv, fun hb => ?_⟩
    rcases Finset.mem_union.mp hb with hAO | hP
    · rcases Finset.mem_union.mp hAO with hA | hO
      · exact (Finset.mem_sdiff.mp hA).2 hv
      obtain ⟨j, hj, huv⟩ := Finset.mem_biUnion.mp hO
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
      exact Finset.disjoint_left.mp (dem.separate hne (Finset.mem_filter.mp hj).2) huv hv
    · obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hP
      obtain ⟨hjI, hjp⟩ := Finset.mem_filter.mp hj
      exact Finset.disjoint_left.mp ((st.fits j hjI).reserved i (fun e => hi (e ▸ hjI)) hjp) hvj hv
  obtain ⟨l, hl, hlen⟩ := short_path bd.pos he (st.max_degree bd dem) hban
    (keep (v := (q i).x) (by simp [Request.ends])) (keep (v := (q i).y) (by simp [Request.ends]))
  have avoid {v} (hv : v ∈ l.toFinset) : v ∉ ban := (Finset.mem_sdiff.mp (hl.vertices hv)).2
  have avoidA {v} (hv : v ∈ l.toFinset) : v ∉ A := fun ha => avoid hv
    (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
  have hallowed : S \ ban ⊆ (q i).allowed S := by
    intro v hv
    obtain ⟨hvS, hvB⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_sdiff.mpr ⟨hvS, fun he => ?_⟩
    obtain ⟨hEx, hn⟩ := Finset.mem_sdiff.mp he
    exact hvB (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hEx, hn⟩)))
  have hcap : (line l).length ≤ ℓ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact hlen.trans ((div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 6 hs) bd.pos.le).trans bd.length)
  refine ⟨l, ⟨⟨hl.mono (Finset.Subset.refl _) hallowed, hcap, ?_⟩, ?_, ?_⟩⟩
  · intro j hne hj
    apply Finset.disjoint_left.mpr
    intro v hv hvj
    have hJ : j ∈ J.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm⟩⟩
    exact avoid hv (Finset.mem_union_left _ (Finset.mem_union_right A (Finset.mem_biUnion.mpr ⟨j, hJ, hvj⟩)))
  · intro j hj hjp
    apply Finset.disjoint_left.mpr
    intro v hv hvj
    have hK : j ∈ K := Finset.mem_filter.mpr ⟨hj, hjp.symm⟩
    exact avoid hv (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hK, hvj⟩))
  · intro v hv hn
    apply lt_of_not_ge
    intro hhot
    have hvS := (Finset.mem_sdiff.mp (hl.vertices hv)).1
    exact avoidA hv (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (mem_hot.mpr ⟨hvS, hhot⟩), hn⟩)

/-- Spent terminal load increases by one exactly when the new request has
this terminal. (For a trivial link even that one allowed unit goes unused.) -/
theorem load_insert [DecidableEq ι] (hi : i ∉ I) (v : ℕ) :
    load q (insert i I) v = load q I v + if v ∈ (q i).ends then 1 else 0 := by
  unfold load
  rw [Finset.filter_insert]
  have hnot : i ∉ I.filter (fun j => v ∈ (q j).ends) := fun h => hi (Finset.mem_filter.mp h).1
  split <;> simp [Finset.card_insert_of_notMem hnot]

/-- Install a fresh link. A cold internal use costs at most two and resets
the bound to `T+2`; a terminal use costs at most the newly charged unit. -/
theorem State.install [DecidableEq ι] (st : State q E S h ℓ I p) (hi : i ∉ I) (fl : Fresh q E S h ℓ I p i l) :
    State q E S h ℓ (insert i I) (Function.update p i l) := by
  let p' := Function.update p i l
  have same {j} (hj : j ∈ I) : p' j = p j := Function.update_of_ne (a := j) (a' := i) (fun e => hi (e ▸ hj)) ..
  have self : p' i = l := Function.update_self ..
  have hU : usedEdges (insert i I) p' = pathEdges l ∪ usedEdges I p := by
    simp only [usedEdges, Finset.biUnion_insert, self]
    rw [Finset.biUnion_congr (s₂ := I) (t₂ := fun j => pathEdges (p j)) rfl (fun j hj => congrArg pathEdges (same hj))]
  have fits : Fits q E S ℓ i l := { fl.fits with path := fl.fits.path.mono Finset.sdiff_subset (Finset.Subset.refl _) }
  have joint {j} (hj : j ∈ I) : Compatible (q i) (q j) l (p j) :=
    ⟨Finset.sdiff_disjoint.mono fl.fits.path.edges (Finset.subset_biUnion_of_mem (fun j => pathEdges (p j)) hj),
      fl.previous j hj⟩
  change State q E S h ℓ (insert i I) p'
  constructor
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rwa [self]
    · rw [same hj]; exact st.fits _ hj
  · intro j hj k hk hjk
    rcases Finset.mem_insert.mp hj with rfl | hjI <;> rcases Finset.mem_insert.mp hk with rfl | hkI
    · exact (hjk rfl).elim
    · rw [self, same hkI]; exact joint hkI
    · rw [self, same hjI]; exact (joint hjI).symm
    · rw [same hjI, same hkI]; exact st.pairs _ hjI _ hkI hjk
  · intro v hv
    rw [hU, load_insert hi]
    have hu : ((nbr (pathEdges l ∪ usedEdges I p) v S).card : ℝ) ≤
        (nbr (pathEdges l) v S).card + (nbr (usedEdges I p) v S).card := by exact_mod_cast degree_union_le ..
    apply hu.trans
    by_cases hvE : v ∈ (q i).ends
    · have h1 := fl.fits.path.degree_le_one S (v := v) (by simpa [Request.ends] using hvE)
      have h1' : ((nbr (pathEdges l) v S).card : ℝ) ≤ 1 := by exact_mod_cast h1
      simp only [hvE, if_true, Nat.cast_add, Nat.cast_one]
      linarith [st.degree v hv]
    · simp only [hvE, if_false, add_zero]
      by_cases hvL : v ∈ l.toFinset
      · have h2 : ((nbr (pathEdges l) v S).card : ℝ) ≤ 2 := by exact_mod_cast fl.fits.path.degree_le_two S v
        linarith [fl.cool v hvL hvE, Nat.cast_nonneg (α := ℝ) (load q I v)]
      · simpa only [degree_zero_of_not_mem S hvL, Nat.cast_zero, zero_add] using st.degree v hv

end EG.Route
