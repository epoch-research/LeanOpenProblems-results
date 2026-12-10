import Submission.EG.Triples

/-! Greedy packet assignment. A color is forbidden if a conflicting triple uses it,
or if the color already contains `D` triples. -/
namespace EG.Pairing

structure Assignment (I : Finset Triple) (c : Triple → ℕ) (D K : ℕ) : Prop where
  color_lt : ∀ t ∈ I, c t < K
  size : ∀ k, (I.filter fun t => c t = k).card ≤ D
  disj : ∀ t ∈ I, ∀ u ∈ I, t ≠ u → c t = c u → Disjoint t.verts u.verts

private theorem available (J : Finset Triple) (t : Triple) (c : Triple → ℕ) {H m D : ℕ}
    (hcard : J.card ≤ m) (hits : (J.filter fun u => ¬ Disjoint t.verts u.verts).card ≤ H)
    (hD : 0 < D) : ∃ k < H + m / D + 1, (J.filter fun u => c u = k).card < D ∧
      ∀ u ∈ J, c u = k → Disjoint t.verts u.verts := by
  classical
  let palette := Finset.range (H + m / D + 1)
  let touching := (J.filter fun u => ¬ Disjoint t.verts u.verts).image c
  let full := palette.filter fun k => D ≤ (J.filter fun u => c u = k).card
  have ht : touching.card ≤ H := Finset.card_image_le.trans hits
  have hf : full.card ≤ m / D := by
    apply (Nat.le_div_iff_mul_le hD).mpr
    calc
      full.card * D = ∑ _k ∈ full, D := by simp
      _ ≤ ∑ k ∈ full, (J.filter fun u => c u = k).card :=
        Finset.sum_le_sum fun _ hk => (Finset.mem_filter.mp hk).2
      _ = (J.filter fun u => c u ∈ full).card := Finset.sum_card_fiberwise_eq_card_filter ..
      _ ≤ J.card := Finset.card_filter_le ..
      _ ≤ m := hcard
  have room : (touching ∪ full).card < palette.card := by
    rw [Finset.card_range]
    have := Finset.card_union_le touching full
    omega
  obtain ⟨k, hk, hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card room
  refine ⟨k, Finset.mem_range.mp hk, lt_of_not_ge ?_, ?_⟩
  · intro h
    exact hfree (Finset.mem_union_right touching (Finset.mem_filter.mpr ⟨hk, h⟩))
  · intro u hu hcu
    by_contra hconf
    exact hfree (Finset.mem_union_left full (Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨hu, hconf⟩, hcu⟩))

private theorem Assignment.install {J : Finset Triple} {c : Triple → ℕ} {D K : ℕ}
    (st : Assignment J c D K) {t : Triple} (ht : t ∉ J) {k : ℕ} (hk : k < K)
    (hroom : (J.filter fun u => c u = k).card < D)
    (fits : ∀ u ∈ J, c u = k → Disjoint t.verts u.verts) :
    ∃ c', Assignment (insert t J) c' D K := by
  classical
  let c' := Function.update c t k
  have newc : c' t = k := Function.update_self ..
  have oldc {u : Triple} (hu : u ∈ J) : c' u = c u :=
    Function.update_of_ne (show u ≠ t from fun h => ht (h ▸ hu)) _ _
  refine ⟨c', ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simpa only [newc] using hk
    · simpa only [oldc hu] using st.color_lt u hu
  · intro j
    have hfilter : (J.filter fun u => c' u = j) = J.filter fun u => c u = j :=
      Finset.filter_congr fun _ hu => by rw [oldc hu]
    rw [Finset.filter_insert, hfilter, newc]
    split_ifs with he
    · subst j
      rw [Finset.card_insert_of_notMem (fun h => ht (Finset.mem_filter.mp h).1)]
      exact hroom
    · exact st.size j
  · intro u hu v hv hn he
    rcases Finset.mem_insert.mp hu with heq | hu'
    · subst u
      have hv' := (Finset.mem_insert.mp hv).resolve_left hn.symm
      exact fits v hv' (by simpa only [newc, oldc hv'] using he.symm)
    · rcases Finset.mem_insert.mp hv with heq | hv'
      · subst v
        exact (fits u hu' (by simpa only [newc, oldc hu'] using he)).symm
      · exact st.disj u hu' v hv' hn (by simpa only [oldc hu', oldc hv'] using he)

/-- One pass suffices: the extra `m / D` colors cover all possible full packets. -/
theorem assign (I : Finset Triple) {H m D : ℕ} (hcard : I.card ≤ m) (hD : 0 < D)
    (hits : ∀ t ∈ I, (I.filter fun u => ¬ Disjoint t.verts u.verts).card ≤ H) :
    ∃ c, Assignment I c D (H + m / D + 1) := by
  classical
  refine Finset.induction_on' (motive := fun J => ∃ c, Assignment J c D (H + m / D + 1)) I ?_ ?_
  · exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  · intro t J ht hsub hnew ih
    obtain ⟨c, st⟩ := ih
    have hj := (Finset.card_le_card hsub).trans hcard
    have hc := (Finset.card_le_card (Finset.filter_subset_filter
      (fun u => ¬ Disjoint t.verts u.verts) hsub)).trans (hits t ht)
    obtain ⟨k, hk, hroom, fits⟩ := available J t c hj hc hD
    exact st.install hnew hk hroom fits

theorem Assignment.card_colors {I c D K} (st : Assignment I c D K) : (I.image c).card ≤ K := by
  have h : I.image c ⊆ Finset.range K := Finset.image_subset_iff.mpr fun t ht =>
    Finset.mem_range.mpr (st.color_lt t ht)
  simpa using Finset.card_le_card h

theorem Assignment.cost {I c D mid m} (st : Assignment I c D (2 * D + mid + m / D + 1)) :
    ((I.image c).card : ℝ) ≤ 10 * ((D : ℝ) + mid + (m : ℝ) / D + 1) := by
  have hc : ((I.image c).card : ℝ) ≤ 2 * (D : ℝ) + mid + ((m / D : ℕ) : ℝ) + 1 := by
    exact_mod_cast st.card_colors
  have hd : ((m / D : ℕ) : ℝ) ≤ (m : ℝ) / D := Nat.cast_div_le
  linarith [show (0 : ℝ) ≤ D by positivity, show (0 : ℝ) ≤ mid by positivity,
    show (0 : ℝ) ≤ (m : ℝ) / D by positivity]

end EG.Pairing
