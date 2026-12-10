import FormalConjecturesUtil
/-! Elementary verified geometric lemmas for Erdős problem 107. -/
open EuclideanGeometry
namespace Erdos107

theorem convexIndep_mono {s t : Set ℝ²} (h : s ⊆ t) (ht : ConvexIndep t) :
    ConvexIndep s := by
  intro a ha hmem
  exact ht a (h ha) (convexHull_mono (Set.sdiff_subset_sdiff_left h) hmem)

theorem hasConvexNGon_mono {n : ℕ} {s t : Set ℝ²} (h : s ⊆ t)
    (hs : HasConvexNGon n s) : HasConvexNGon n t := by
  obtain ⟨S, hc, hS, hI⟩ := hs
  exact ⟨S, hc, hS.trans h, hI⟩

theorem hasConvexNGon_le {m n : ℕ} {s : Set ℝ²} (hmn : m ≤ n)
    (hs : HasConvexNGon n s) : HasConvexNGon m s := by
  obtain ⟨S, hc, hS, hI⟩ := hs
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (hc ▸ hmn)
  exact ⟨T, hcard, (Finset.coe_subset.mpr hT).trans hS,
    convexIndep_mono (Finset.coe_subset.mpr hT) hI⟩

theorem hasConvexNGon_card_le {n : ℕ} {s : Finset ℝ²}
    (hs : HasConvexNGon n (s : Set ℝ²)) : n ≤ s.card := by
  obtain ⟨S, hc, hS, _⟩ := hs
  exact hc ▸ Finset.card_le_card (Finset.coe_subset.mp hS)


theorem not_mem_convexHull_pair {a b c : ℝ²} (h : ¬ Collinear ℝ {a, b, c}) :
    a ∉ convexHull ℝ ({b, c} : Set ℝ²) := by
  intro ha
  exact h (collinear_insert_of_mem_affineSpan_pair (convexHull_subset_affineSpan _ ha))

theorem convexIndep_triple {a b c : ℝ²} (h : ¬ Collinear ℝ {a, b, c}) :
    ConvexIndep ({a, b, c} : Set ℝ²) := by
  intro x hx hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hx | hx | hx
  · subst x
    apply not_mem_convexHull_pair h
    apply convexHull_mono (t := ({b, c} : Set ℝ²)) ?_ hmem
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  · subst x
    apply not_mem_convexHull_pair (a := b) (b := a) (c := c)
        (by simpa only [Set.insert_comm] using h)
    apply convexHull_mono (t := ({a, c} : Set ℝ²)) ?_ hmem
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  · subst x
    apply not_mem_convexHull_pair (a := c) (b := a) (c := b)
        (by rw [Set.insert_comm c a, Set.pair_comm c b]; exact h)
    apply convexHull_mono (t := ({a, b} : Set ℝ²)) ?_ hmem
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto

theorem convexIndep_of_card_three {s : Finset ℝ²} (hc : s.card = 3)
    (hs : NonTrilinear (s : Set ℝ²)) : ConvexIndep (s : Set ℝ²) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc
  simp only [Finset.coe_insert, Finset.coe_singleton] at hs ⊢
  apply convexIndep_triple
  exact hs (by simp) (by simp) (by simp) hab hbc hac

theorem hasConvexNGon_three {s : Finset ℝ²} (hc : 3 ≤ s.card)
    (hs : NonTrilinear (s : Set ℝ²)) : HasConvexNGon 3 (s : Set ℝ²) := by
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hc
  refine ⟨t, ht, Finset.coe_subset.mpr hts, convexIndep_of_card_three ht ?_⟩
  exact Set.Triplewise.mono (Finset.coe_subset.mpr hts) hs


/-- Planar Carathéodory: three points suffice to witness convex-hull membership. -/
theorem planar_caratheodory {s : Set ℝ²} {x : ℝ²} (hx : x ∈ convexHull ℝ s) :
    ∃ t : Finset ℝ², (t : Set ℝ²) ⊆ s ∧ t.card ≤ 3 ∧
      x ∈ convexHull ℝ (t : Set ℝ²) := by
  classical
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨t, ht, hi, hx⟩ := hx
  refine ⟨t, ht, ?_, hx⟩
  have hc := hi.card_le_finrank_succ
  have hr := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → ℝ²)))
  simp only [Fintype.card_coe] at hc
  have he : Module.finrank ℝ ℝ² = 2 := finrank_euclideanSpace_fin
  omega

/-- A finite planar set is in convex position exactly when all its subsets of
at most four points are in convex position. -/
theorem convexIndep_iff_small_subsets (s : Finset ℝ²) :
    ConvexIndep (s : Set ℝ²) ↔
      ∀ t ⊆ s, t.card ≤ 4 → ConvexIndep (t : Set ℝ²) := by
  classical
  constructor
  · intro hs t hts _
    exact convexIndep_mono (Finset.coe_subset.mpr hts) hs
  · intro h a ha hmem
    obtain ⟨t, ht, hcard, hconv⟩ := planar_caratheodory hmem
    have hat : a ∉ t := fun hh ↦ (ht hh).2 (Set.mem_singleton _)
    have hsub : insert a t ⊆ s := by
      refine Finset.insert_subset_iff.mpr ⟨ha, ?_⟩
      intro b hb
      exact (ht hb).1
    have hsmall : (insert a t).card ≤ 4 := by
      rw [Finset.card_insert_of_notMem hat]
      omega
    apply h (insert a t) hsub hsmall a (by simp)
    apply convexHull_mono (s := (t : Set ℝ²)) ?_ hconv
    intro b hb
    exact ⟨by simp [hb], fun hba ↦ hat (hba ▸ hb)⟩

/-- For a set with at least four points, it suffices to check exactly the
four-point subsets. -/
theorem convexIndep_iff_four_subsets (s : Finset ℝ²) (hs : 4 ≤ s.card) :
    ConvexIndep (s : Set ℝ²) ↔
      ∀ t ⊆ s, t.card = 4 → ConvexIndep (t : Set ℝ²) := by
  constructor
  · intro hi t hts _
    exact convexIndep_mono (Finset.coe_subset.mpr hts) hi
  · intro h
    apply (convexIndep_iff_small_subsets s).mpr
    intro t hts hcard
    obtain ⟨u, htu, hus, hucard⟩ := Finset.exists_subsuperset_card_eq hts hcard hs
    exact convexIndep_mono (Finset.coe_subset.mpr htu) (h u hus hucard)

end Erdos107
