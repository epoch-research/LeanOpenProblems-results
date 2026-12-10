import FormalConjecturesUtil

/-!
# Finite counting lemmas for rich unit spheres in the plane

These helpers prove finiteness and pair-incidence bounds, not an asymptotic estimate.
All definitions are local to `Erdos104.Counting` and independent of the problem specification.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104.Counting

/-- Unit spheres containing at least `k` points of the finite point set `P`. -/
noncomputable def richUnitSpheres (P : Finset ℝ²) (k : ℕ) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ k ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}

/-- Enlarging the point set preserves richness. -/
theorem richUnitSpheres_mono_points {P Q : Finset ℝ²} (hPQ : P ⊆ Q) (k : ℕ) :
    richUnitSpheres P k ⊆ richUnitSpheres Q k := by
  intro s hs
  refine ⟨hs.1, hs.2.trans (Set.ncard_le_ncard ?_ ?_)⟩
  · intro p hp
    exact ⟨hPQ hp.1, hp.2⟩
  · exact Q.finite_toSet.subset (fun _ hp => hp.1)

/-- Raising the richness threshold can only remove spheres. -/
theorem richUnitSpheres_antitone_threshold (P : Finset ℝ²) :
    Antitone (richUnitSpheres P) := by
  intro k l hkl s hs
  exact ⟨hs.1, hkl.trans hs.2⟩

/-- Three distinct points determine at most one sphere in the Euclidean plane. -/
theorem sphere_eq_of_three {s t : Sphere ℝ²} {a b c : ℝ²}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (ha' : a ∈ t) (hb' : b ∈ t) (hc' : c ∈ t) : s = t := by
  by_contra hst
  obtain h | h := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (V := ℝ²) finrank_euclideanSpace_fin hst hab ha hb hc ha' hb' hc'
  · exact hac h.symm
  · exact hbc h.symm

/-- The center map is injective when the radius is fixed to one. -/
theorem center_injOn_unit_spheres :
    Set.InjOn (Sphere.center : Sphere ℝ² → ℝ²) {s | s.radius = 1} := by
  intro s hs t ht hst
  exact Sphere.ext hst (hs.trans ht.symm)

/-- In particular, centers distinguish members of every rich-unit-sphere family. -/
theorem richUnitSpheres_center_injective (P : Finset ℝ²) (k : ℕ) :
    Function.Injective (fun s : richUnitSpheres P k => (s : Sphere ℝ²).center) := by
  intro s t hst
  apply Subtype.ext
  exact center_injOn_unit_spheres s.property.1 t.property.1 hst

/-- Unit-distance incidence is symmetric between a point and a sphere center. -/
theorem mem_dual_unit_sphere {s : Sphere ℝ²} {p : ℝ²}
    (hr : s.radius = 1) (hp : p ∈ s) : s.center ∈ (⟨p, 1⟩ : Sphere ℝ²) := by
  change dist s.center p = 1
  simpa only [dist_comm, hr] using (mem_sphere.mp hp)

/-- At most two distinct unit spheres pass through two given distinct points. -/
theorem unit_spheres_through_pair_card_le_two
    (C : Finset (Sphere ℝ²)) {a b : ℝ²} (hab : a ≠ b)
    (hr : ∀ s ∈ C, s.radius = 1)
    (ha : ∀ s ∈ C, a ∈ s) (hb : ∀ s ∈ C, b ∈ s) : C.card ≤ 2 := by
  by_contra! hC
  obtain ⟨s, t, u, hs, ht, hu, hst, hsu, htu⟩ := Finset.two_lt_card_iff.mp hC
  have hi : ∀ x ∈ C, ∀ y ∈ C, x.center = y.center → x = y := by
    intro x hx y hy hxy
    exact center_injOn_unit_spheres (hr x hx) (hr y hy) hxy
  have h := sphere_eq_of_three
    (mt (hi s hs t ht) hst) (mt (hi s hs u hu) hsu) (mt (hi t ht u hu) htu)
    (mem_dual_unit_sphere (hr s hs) (ha s hs))
    (mem_dual_unit_sphere (hr t ht) (ha t ht))
    (mem_dual_unit_sphere (hr u hu) (ha u hu))
    (mem_dual_unit_sphere (hr s hs) (hb s hs))
    (mem_dual_unit_sphere (hr t ht) (hb t ht))
    (mem_dual_unit_sphere (hr u hu) (hb u hu))
  exact hab (congrArg Sphere.center h)

/-- The set version of the two-point family. -/
def unitSpheresThroughPair (a b : ℝ²) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ a ∈ s ∧ b ∈ s}

/-- Finiteness here does not presuppose finiteness of a rich-sphere family. -/
theorem unitSpheresThroughPair_finite {a b : ℝ²} (hab : a ≠ b) :
    (unitSpheresThroughPair a b).Finite := by
  classical
  by_contra hinf
  obtain ⟨C, hC, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf 3
  have hle := unit_spheres_through_pair_card_le_two C hab
    (fun s hs => (hC hs).1)
    (fun s hs => (hC hs).2.1)
    (fun s hs => (hC hs).2.2)
  omega

/-- The natural cardinality of the two-point family is at most two. -/
theorem unitSpheresThroughPair_ncard_le_two {a b : ℝ²} (hab : a ≠ b) :
    (unitSpheresThroughPair a b).ncard ≤ 2 := by
  classical
  let hfin := unitSpheresThroughPair_finite hab
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact unit_spheres_through_pair_card_le_two hfin.toFinset hab
    (fun s hs => (hfin.mem_toFinset.mp hs).1)
    (fun s hs => (hfin.mem_toFinset.mp hs).2.1)
    (fun s hs => (hfin.mem_toFinset.mp hs).2.2)

/-- Choose three incident points on each sphere. Three-point uniqueness makes this
choice injective, giving both finiteness and the elementary triple bound. -/
theorem richUnitSpheres_finite_and_triple_bound (P : Finset ℝ²) {k : ℕ} (hk : 3 ≤ k) :
    (richUnitSpheres P k).Finite ∧ (richUnitSpheres P k).ncard ≤ P.card.choose 3 := by
  classical
  have choose_triple : ∀ s : richUnitSpheres P k,
      ∃ t : ↥(P.powersetCard 3), ∀ p ∈ (t : Finset ℝ²), p ∈ (s : Sphere ℝ²) := by
    intro s
    have h3 : 3 ≤ (P.filter (fun p => p ∈ (s : Sphere ℝ²))).card := by
      simpa only [Finset.mem_coe, ← Finset.coe_filter, Set.ncard_coe_finset]
        using hk.trans s.property.2
    obtain ⟨t, hsub, hcard⟩ := Finset.exists_subset_card_eq h3
    refine ⟨⟨t, Finset.mem_powersetCard.mpr ⟨?_, hcard⟩⟩, ?_⟩
    · exact hsub.trans (Finset.filter_subset _ _)
    · intro p hp
      exact (Finset.mem_filter.mp (hsub hp)).2
  choose f hf using choose_triple
  have hinj : Function.Injective f := by
    intro s t hst
    have hcard : (f s : Finset ℝ²).card = 3 :=
      (Finset.mem_powersetCard.mp (f s).property).2
    obtain ⟨a, b, c, hab, hac, hbc, habc⟩ := Finset.card_eq_three.mp hcard
    have hst' : (f s : Finset ℝ²) = (f t : Finset ℝ²) := congrArg Subtype.val hst
    have hs : ∀ p ∈ ({a, b, c} : Finset ℝ²), p ∈ (s : Sphere ℝ²) := by
      simpa only [habc] using hf s
    have ht : ∀ p ∈ ({a, b, c} : Finset ℝ²), p ∈ (t : Sphere ℝ²) := by
      simpa only [← hst', habc] using hf t
    apply Subtype.ext
    exact sphere_eq_of_three hab hac hbc
      (hs a (by simp)) (hs b (by simp)) (hs c (by simp))
      (ht a (by simp)) (ht b (by simp)) (ht c (by simp))
  have : Finite (richUnitSpheres P k) := Finite.of_injective f hinj
  refine ⟨Set.toFinite _, ?_⟩
  let : Fintype (richUnitSpheres P k) := Fintype.ofFinite _
  have h := Fintype.card_le_of_injective f hinj
  simpa only [Set.fintypeCard_eq_ncard, Fintype.card_coe, Finset.card_powersetCard] using h

/-- Rich unit spheres form a finite set for every threshold at least three. -/
theorem richUnitSpheres_finite (P : Finset ℝ²) {k : ℕ} (hk : 3 ≤ k) :
    (richUnitSpheres P k).Finite :=
  (richUnitSpheres_finite_and_triple_bound P hk).1

/-- The number of rich unit spheres is bounded by the number of point triples. -/
theorem richUnitSpheres_ncard_le_choose_three (P : Finset ℝ²) {k : ℕ} (hk : 3 ≤ k) :
    (richUnitSpheres P k).ncard ≤ P.card.choose 3 :=
  (richUnitSpheres_finite_and_triple_bound P hk).2

/-- Double counting the incidences between a finite family of rich unit spheres and
unordered pairs from `P`. Each sphere contributes at least `k.choose 2` pairs, and
three-point uniqueness applied to dual unit spheres bounds every pair's degree by two. -/
theorem richUnitSpheres_finset_pair_bound (P : Finset ℝ²) (k : ℕ)
    (C : Finset (Sphere ℝ²)) (hC : ∀ s ∈ C, s ∈ richUnitSpheres P k) :
    k.choose 2 * C.card ≤ 2 * P.card.choose 2 := by
  classical
  let B := P.powersetCard 2
  let r : Sphere ℝ² → Finset ℝ² → Prop := fun s b => ∀ p ∈ b, p ∈ s
  have hrow : ∀ s ∈ C, k.choose 2 ≤ (Finset.bipartiteAbove r B s).card := by
    intro s hs
    have heq : Finset.bipartiteAbove r B s = (P.filter (fun p => p ∈ s)).powersetCard 2 := by
      ext b
      simp only [Finset.mem_bipartiteAbove, Finset.mem_powersetCard, B, r]
      constructor
      · rintro ⟨⟨hsub, hcard⟩, hr⟩
        exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hsub hp, hr p hp⟩, hcard⟩
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hsub hp)).1, hcard⟩,
          fun p hp => (Finset.mem_filter.mp (hsub hp)).2⟩
    rw [heq, Finset.card_powersetCard]
    have hk : k ≤ (P.filter (fun p => p ∈ s)).card := by
      simpa only [Finset.mem_coe, ← Finset.coe_filter, Set.ncard_coe_finset]
        using (hC s hs).2
    exact Nat.choose_le_choose 2 hk
  have hcol : ∀ b ∈ B, (Finset.bipartiteBelow r C b).card ≤ 2 := by
    intro b hb
    have hcard : b.card = 2 := (Finset.mem_powersetCard.mp hb).2
    obtain ⟨a, a', haa', hb⟩ := Finset.card_eq_two.mp hcard
    apply unit_spheres_through_pair_card_le_two _ haa'
    · intro s hs
      exact (hC s (Finset.mem_filter.mp hs).1).1
    · intro s hs
      exact (Finset.mem_filter.mp hs).2 a (by simp [hb])
    · intro s hs
      exact (Finset.mem_filter.mp hs).2 a' (by simp [hb])
  have hcount := Finset.card_mul_le_card_mul r hrow hcol
  simpa only [B, Finset.card_powersetCard, mul_comm] using hcount

/-- The general pair-count bound. This statement holds for every natural threshold:
when the set is infinite, `Set.ncard` is zero. For `k ≥ 3`, the chosen-triple argument
above ensures that `ncard` is the actual finite cardinality. -/
theorem richUnitSpheres_pair_bound (P : Finset ℝ²) (k : ℕ) :
    k.choose 2 * (richUnitSpheres P k).ncard ≤ 2 * P.card.choose 2 := by
  classical
  rcases (richUnitSpheres P k).finite_or_infinite with hfin | hinf
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact richUnitSpheres_finset_pair_bound P k hfin.toFinset
      (fun _ hs => hfin.mem_toFinset.mp hs)
  · simp only [hinf.ncard, mul_zero, Nat.zero_le]

/-- The double-count bound also gives finiteness at the smaller threshold two. -/
theorem richUnitSpheres_finite_of_two_le (P : Finset ℝ²) {k : ℕ} (hk : 2 ≤ k) :
    (richUnitSpheres P k).Finite := by
  classical
  by_contra hinf
  obtain ⟨C, hC, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (2 * P.card.choose 2 + 1)
  have hbound := richUnitSpheres_finset_pair_bound P k C (fun _ hs => hC hs)
  have hkchoose : 1 ≤ k.choose 2 := by
    simpa only [Nat.choose_self] using Nat.choose_le_choose 2 hk
  have hle : C.card ≤ k.choose 2 * C.card := by
    simpa only [one_mul] using Nat.mul_le_mul_right C.card hkchoose
  have := hle.trans hbound
  omega

/-- The requested specialization at richness three. -/
theorem richUnitSpheres_three_pair_bound (P : Finset ℝ²) :
    3 * (richUnitSpheres P 3).ncard ≤ 2 * P.card.choose 2 := by
  simpa only [show Nat.choose 3 2 = 3 by decide] using richUnitSpheres_pair_bound P 3

/-- Cardinalities are monotone in the point set at every finite-family threshold. -/
theorem richUnitSpheres_ncard_mono_points {P Q : Finset ℝ²} (hPQ : P ⊆ Q)
    {k : ℕ} (hk : 2 ≤ k) :
    (richUnitSpheres P k).ncard ≤ (richUnitSpheres Q k).ncard :=
  Set.ncard_le_ncard (richUnitSpheres_mono_points hPQ k)
    (richUnitSpheres_finite_of_two_le Q hk)

/-- Cardinalities are antitone in the richness threshold, starting at two. -/
theorem richUnitSpheres_ncard_antitone_threshold (P : Finset ℝ²)
    {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) :
    (richUnitSpheres P l).ncard ≤ (richUnitSpheres P k).ncard :=
  Set.ncard_le_ncard (richUnitSpheres_antitone_threshold P hkl)
    (richUnitSpheres_finite_of_two_le P hk)

/- Exact-cardinality maxima for the three-rich count. -/

/-- The three-rich count, kept separate from any specification-level definitions. -/
noncomputable def richThreeCount (P : Finset ℝ²) : ℕ := (richUnitSpheres P 3).ncard

/-- Values attained by the three-rich count on point sets of exactly `n` points. -/
noncomputable def attainableRichThreeCounts (n : ℕ) : Set ℕ :=
  {m | ∃ P : Finset ℝ², P.card = n ∧ richThreeCount P = m}

/-- The natural supremum of the attainable counts. -/
noncomputable def maxRichThreeCount (n : ℕ) : ℕ := sSup (attainableRichThreeCounts n)

theorem attainableRichThreeCounts_bddAbove (n : ℕ) :
    BddAbove (attainableRichThreeCounts n) := by
  refine ⟨n.choose 3, ?_⟩
  rintro m ⟨P, hcard, rfl⟩
  simpa only [richThreeCount, hcard] using richUnitSpheres_ncard_le_choose_three P (k := 3) le_rfl

theorem attainableRichThreeCounts_nonempty (n : ℕ) :
    (attainableRichThreeCounts n).Nonempty := by
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq ℝ² n
  exact ⟨richThreeCount P, P, hP, rfl⟩

/-- The natural supremum is realized by a point set of exactly `n` points. -/
theorem maxRichThreeCount_attained (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ richThreeCount P = maxRichThreeCount n :=
  Nat.sSup_mem (attainableRichThreeCounts_nonempty n) (attainableRichThreeCounts_bddAbove n)

theorem richThreeCount_le_max (P : Finset ℝ²) :
    richThreeCount P ≤ maxRichThreeCount P.card :=
  le_csSup (attainableRichThreeCounts_bddAbove P.card) ⟨P, rfl, rfl⟩

/-- The pair-count bound remains valid for the attained maximum. -/
theorem maxRichThreeCount_pair_bound (n : ℕ) :
    3 * maxRichThreeCount n ≤ 2 * n.choose 2 := by
  obtain ⟨P, hP, hcount⟩ := maxRichThreeCount_attained n
  have hbound : 3 * richThreeCount P ≤ 2 * P.card.choose 2 :=
    richUnitSpheres_three_pair_bound P
  simpa only [hP, hcount] using hbound

end Erdos104.Counting
