import FormalConjecturesUtil

/-!
# Foundational counting lemmas for unit circles

Standalone definitions equivalent to the finite-configuration definitions in Erdős problem 104.
This file does not import `Submission.Spec` or either of its conjectural declarations.
All circles are bundled `EuclideanGeometry.Sphere ℝ²`; distinctness is bundled equality.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104Counts

/-- The circles of radius one containing at least three points of `P`. -/
def qualifyingCircles (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}

/-- The number of qualifying unit circles, with the same explicit set as in the specification. -/
noncomputable def unitCircleCount (P : Finset ℝ²) : ℕ :=
  Set.ncard {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}

/-- The counts attained by configurations of exactly `n` points. -/
noncomputable def possibleUnitCircleCounts (n : ℕ) : Set ℕ :=
  {k | ∃ P : Finset ℝ², P.card = n ∧ unitCircleCount P = k}

/-- The supremum of the possible counts; below it is proved to be attained. -/
noncomputable def maxUnitCircleCount (n : ℕ) : ℕ :=
  sSup (possibleUnitCircleCounts n)

/-- The finite set of points of a configuration on a circle. -/
noncomputable def pointsOn (P : Finset ℝ²) (s : Sphere ℝ²) : Finset ℝ² := by
  classical
  exact P.filter (fun p => p ∈ s)

@[simp] theorem mem_pointsOn {P : Finset ℝ²} {s : Sphere ℝ²} {p : ℝ²} :
    p ∈ pointsOn P s ↔ p ∈ P ∧ p ∈ s := by
  classical
  simp [pointsOn]

@[simp] theorem coe_pointsOn (P : Finset ℝ²) (s : Sphere ℝ²) :
    (pointsOn P s : Set ℝ²) = {p ∈ (P : Set ℝ²) | p ∈ s} := by
  ext p
  simp

@[simp] theorem ncard_pointsOn (P : Finset ℝ²) (s : Sphere ℝ²) :
    {p ∈ (P : Set ℝ²) | p ∈ s}.ncard = (pointsOn P s).card := by
  rw [← coe_pointsOn, Set.ncard_coe_finset]

@[simp] theorem mem_qualifyingCircles {P : Finset ℝ²} {s : Sphere ℝ²} :
    s ∈ qualifyingCircles P ↔ s.radius = 1 ∧ 3 ≤ (pointsOn P s).card := by
  change (s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard) ↔ _
  rw [ncard_pointsOn]

/-- Three distinct common points determine a bundled circle in the Euclidean plane.
No radius or noncollinearity hypothesis is needed: the three memberships already suffice. -/
theorem sphere_eq_of_three_mem {s t : Sphere ℝ²} {a b c : ℝ²}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (has : a ∈ s) (hbs : b ∈ s) (hcs : c ∈ s)
    (hat : a ∈ t) (hbt : b ∈ t) (hct : c ∈ t) : s = t := by
  by_contra hst
  rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp) hst hab
    has hbs hcs hat hbt hct with h | h
  · exact hac h.symm
  · exact hbc h.symm

/-- A three-element finite set lies on at most one circle. -/
theorem sphere_eq_of_triple_subset {T : Finset ℝ²} (hT : T.card = 3)
    {s t : Sphere ℝ²} (hs : ∀ p ∈ T, p ∈ s) (ht : ∀ p ∈ T, p ∈ t) : s = t := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < T.card by omega)
  exact sphere_eq_of_three_mem hab hac hbc (hs a ha) (hs b hb) (hs c hc)
    (ht a ha) (ht b hb) (ht c hc)

/-- Every qualifying circle has a three-element witness from `P`. -/
theorem exists_triple_of_qualifying {P : Finset ℝ²} {s : Sphere ℝ²}
    (hs : s ∈ qualifyingCircles P) :
    ∃ T ∈ P.powersetCard 3, ∀ p ∈ T, p ∈ s := by
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq (mem_qualifyingCircles.mp hs).2
  refine ⟨T, Finset.mem_powersetCard.mpr ⟨?_, hc⟩, ?_⟩
  · intro p hp
    exact (mem_pointsOn.mp (hT hp)).1
  · intro p hp
    exact (mem_pointsOn.mp (hT hp)).2

/-- Assigning a witnessing triple injects qualifying circles into the three-element subsets of `P`.
This proves finiteness without relying on the zero value of `Set.ncard` for infinite sets. -/
theorem nonempty_qualifyingCircles_embedding (P : Finset ℝ²) :
    Nonempty (qualifyingCircles P ↪ ↥(P.powersetCard 3)) := by
  classical
  choose T hT hmem using fun s : qualifyingCircles P => exists_triple_of_qualifying s.property
  refine ⟨⟨fun s => ⟨T s, hT s⟩, ?_⟩⟩
  intro s t h
  apply Subtype.ext
  have heq : T s = T t := congrArg Subtype.val h
  apply sphere_eq_of_triple_subset (Finset.mem_powersetCard.mp (hT s)).2 (hmem s)
  simpa only [heq] using hmem t

/-- There are only finitely many qualifying unit circles for a finite configuration. -/
theorem qualifyingCircles_finite (P : Finset ℝ²) : (qualifyingCircles P).Finite := by
  obtain ⟨f⟩ := nonempty_qualifyingCircles_embedding P
  exact Set.finite_coe_iff.mp (Finite.of_injective f f.injective)

/-- Triple counting: `M(P) ≤ (|P| choose 3)`. -/
theorem unitCircleCount_le_choose (P : Finset ℝ²) : unitCircleCount P ≤ P.card.choose 3 := by
  obtain ⟨f⟩ := nonempty_qualifyingCircles_embedding P
  simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, unitCircleCount, qualifyingCircles] using
    Nat.card_le_card_of_injective f f.injective

/-- All unit circles through a specified pair, without any ambient configuration. -/
def unitCirclesThroughPair (a b : ℝ²) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ a ∈ s ∧ b ∈ s}

/-- If two different unit circles pass through two distinct points, every other such circle
is one of those two. Apply the two-circle intersection theorem to the possible centers. -/
theorem eq_or_eq_of_mem_unitCirclesThroughPair {a b : ℝ²} (hab : a ≠ b)
    {s t u : Sphere ℝ²} (hst : s ≠ t)
    (hs : s ∈ unitCirclesThroughPair a b) (ht : t ∈ unitCirclesThroughPair a b)
    (hu : u ∈ unitCirclesThroughPair a b) : u = s ∨ u = t := by
  let ca : Sphere ℝ² := ⟨a, 1⟩
  let cb : Sphere ℝ² := ⟨b, 1⟩
  have hcab : ca ≠ cb := fun h => hab (congrArg Sphere.center h)
  have hcenters : s.center ≠ t.center :=
    (Sphere.center_ne_iff_ne_of_mem hs.2.1 ht.2.1).mpr hst
  have centers_mem (v : Sphere ℝ²) (hv : v ∈ unitCirclesThroughPair a b) :
      v.center ∈ ca ∧ v.center ∈ cb := by
    constructor
    · change dist v.center a = 1
      rw [dist_comm, ← hv.1]
      exact mem_sphere.mp hv.2.1
    · change dist v.center b = 1
      rw [dist_comm, ← hv.1]
      exact mem_sphere.mp hv.2.2
  rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp) hcab hcenters
    (centers_mem s hs).1 (centers_mem t ht).1 (centers_mem u hu).1
    (centers_mem s hs).2 (centers_mem t ht).2 (centers_mem u hu).2 with h | h
  · exact Or.inl (Sphere.ext h (hu.1.trans hs.1.symm))
  · exact Or.inr (Sphere.ext h (hu.1.trans ht.1.symm))

/-- Through two distinct points there are finitely many unit circles, and at most two.
The finiteness assertion is separate from the `ncard` bound, so the latter is not vacuous. -/
theorem unitCirclesThroughPair_finite_and_ncard_le_two {a b : ℝ²} (hab : a ≠ b) :
    (unitCirclesThroughPair a b).Finite ∧ (unitCirclesThroughPair a b).ncard ≤ 2 := by
  rcases (unitCirclesThroughPair a b).subsingleton_or_nontrivial with h | ⟨s, hs, t, ht, hst⟩
  · refine ⟨h.finite, le_trans ?_ (by decide : 1 ≤ 2)⟩
    exact (Set.ncard_le_one_iff h.finite).mpr (fun ha hb => h ha hb)
  · have hsub : unitCirclesThroughPair a b ⊆ {s, t} := by
      intro u hu
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
        eq_or_eq_of_mem_unitCirclesThroughPair hab hst hs ht hu
    have hfin : ({s, t} : Set (Sphere ℝ²)).Finite := (Set.finite_singleton t).insert s
    refine ⟨hfin.subset hsub, ?_⟩
    exact (Set.ncard_le_ncard hsub hfin).trans_eq (Set.ncard_pair hst)

theorem unitCirclesThroughPair_finite {a b : ℝ²} (hab : a ≠ b) :
    (unitCirclesThroughPair a b).Finite :=
  (unitCirclesThroughPair_finite_and_ncard_le_two hab).1

theorem unitCirclesThroughPair_ncard_le_two {a b : ℝ²} (hab : a ≠ b) :
    (unitCirclesThroughPair a b).ncard ≤ 2 :=
  (unitCirclesThroughPair_finite_and_ncard_le_two hab).2

open scoped Classical in
/-- Filtering the `k`-element subsets of a configuration by membership in a circle is the
same as taking the `k`-element subsets of its points on that circle. -/
theorem filter_powersetCard_eq (P : Finset ℝ²) (s : Sphere ℝ²) (k : ℕ) :
    (P.powersetCard k).filter (fun T => ∀ p ∈ T, p ∈ s) =
      (pointsOn P s).powersetCard k := by
  classical
  ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hTP, hcard⟩, hs⟩
    exact ⟨fun p hp => mem_pointsOn.mpr ⟨hTP hp, hs p hp⟩, hcard⟩
  · rintro ⟨hT, hcard⟩
    exact ⟨⟨fun p hp => (mem_pointsOn.mp (hT hp)).1, hcard⟩,
      fun p hp => (mem_pointsOn.mp (hT hp)).2⟩

/-- Double-counting pairs on qualifying circles: each circle contributes at least three pairs,
and each pair belongs to at most two unit circles. -/
theorem three_mul_unitCircleCount_le_two_mul_choose (P : Finset ℝ²) :
    3 * unitCircleCount P ≤ 2 * P.card.choose 2 := by
  classical
  let C := (qualifyingCircles_finite P).toFinset
  let R : Sphere ℝ² → Finset ℝ² → Prop := fun s T => ∀ p ∈ T, p ∈ s
  have h := Finset.card_mul_le_card_mul R (s := C) (t := P.powersetCard 2)
    (m := 3) (n := 2) ?_ ?_
  · have hcard : C.card = unitCircleCount P :=
      (Set.ncard_eq_toFinset_card (qualifyingCircles P) (qualifyingCircles_finite P)).symm
    simpa only [hcard, Finset.card_powersetCard, Nat.mul_comm] using h
  · intro s hs
    have hsQ : s ∈ qualifyingCircles P := (qualifyingCircles_finite P).mem_toFinset.mp hs
    have hs3 := (mem_qualifyingCircles.mp hsQ).2
    change 3 ≤ ((P.powersetCard 2).filter (fun T => ∀ p ∈ T, p ∈ s)).card
    rw [filter_powersetCard_eq, Finset.card_powersetCard]
    exact (by decide : 3 = Nat.choose 3 2) ▸ Nat.choose_le_choose 2 hs3
  · intro T hT
    obtain ⟨a, b, hab, hTab⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hT).2
    have hsub : (C.bipartiteBelow R T : Set (Sphere ℝ²)) ⊆ unitCirclesThroughPair a b := by
      intro s hs
      obtain ⟨hsC, hsT⟩ := (Finset.mem_bipartiteBelow R).mp hs
      have hsQ : s ∈ qualifyingCircles P := (qualifyingCircles_finite P).mem_toFinset.mp hsC
      refine ⟨(mem_qualifyingCircles.mp hsQ).1, hsT a ?_, hsT b ?_⟩ <;> simp [hTab]
    have hle := Set.ncard_le_ncard hsub (unitCirclesThroughPair_finite hab)
    rw [Set.ncard_coe_finset] at hle
    exact hle.trans (unitCirclesThroughPair_ncard_le_two hab)

/-- The quadratic pair-incidence bound `3 M(P) ≤ |P| (|P| - 1)`. -/
theorem three_mul_unitCircleCount_le (P : Finset ℝ²) :
    3 * unitCircleCount P ≤ P.card * (P.card - 1) := by
  calc
    3 * unitCircleCount P ≤ 2 * P.card.choose 2 :=
      three_mul_unitCircleCount_le_two_mul_choose P
    _ ≤ P.card * (P.card - 1) := by
      rw [Nat.choose_two_right, Nat.mul_comm]
      exact Nat.div_mul_le_self _ _

/-- There exists a configuration of every finite cardinality, so the possible-count set is
nonempty even for `n = 0`. -/
theorem possibleUnitCircleCounts_nonempty (n : ℕ) : (possibleUnitCircleCounts n).Nonempty := by
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq ℝ² n
  exact ⟨unitCircleCount P, P, hP, rfl⟩

/-- All possible counts are bounded by the number of triples. -/
theorem possibleUnitCircleCounts_bddAbove (n : ℕ) : BddAbove (possibleUnitCircleCounts n) := by
  refine ⟨n.choose 3, ?_⟩
  rintro k ⟨P, hP, rfl⟩
  simpa only [← hP] using unitCircleCount_le_choose P

/-- The set of possible counts is finite. -/
theorem possibleUnitCircleCounts_finite (n : ℕ) : (possibleUnitCircleCounts n).Finite := by
  obtain ⟨B, hB⟩ := possibleUnitCircleCounts_bddAbove n
  exact (Set.finite_Iic B).subset hB

/-- The natural-number supremum of the possible counts is itself possible. -/
theorem maxUnitCircleCount_mem (n : ℕ) : maxUnitCircleCount n ∈ possibleUnitCircleCounts n := by
  exact Nat.sSup_mem (possibleUnitCircleCounts_nonempty n) (possibleUnitCircleCounts_bddAbove n)

/-- A configuration of `n` points actually realizes the maximum. -/
theorem maxUnitCircleCount_attained (n : ℕ) :
    ∃ P : Finset ℝ², P.card = n ∧ unitCircleCount P = maxUnitCircleCount n :=
  maxUnitCircleCount_mem n

/-- Every configuration is bounded by the maximum for its cardinality. -/
theorem unitCircleCount_le_max (P : Finset ℝ²) : unitCircleCount P ≤ maxUnitCircleCount P.card := by
  exact le_csSup (possibleUnitCircleCounts_bddAbove P.card) ⟨P, rfl, rfl⟩

/-- In particular the supremum is a genuine greatest element, not a junk supremum. -/
theorem maxUnitCircleCount_isGreatest (n : ℕ) :
    IsGreatest (possibleUnitCircleCounts n) (maxUnitCircleCount n) := by
  refine ⟨maxUnitCircleCount_mem n, ?_⟩
  rintro k ⟨P, hP, rfl⟩
  simpa only [hP] using unitCircleCount_le_max P

/-- Triple bound for the extremal count. -/
theorem maxUnitCircleCount_le_choose (n : ℕ) : maxUnitCircleCount n ≤ n.choose 3 := by
  obtain ⟨P, hP, hmax⟩ := maxUnitCircleCount_attained n
  simpa only [hP, hmax] using unitCircleCount_le_choose P

/-- Pair-incidence bound for the extremal count. -/
theorem three_mul_maxUnitCircleCount_le (n : ℕ) : 3 * maxUnitCircleCount n ≤ n * (n - 1) := by
  obtain ⟨P, hP, hmax⟩ := maxUnitCircleCount_attained n
  simpa only [hP, hmax] using three_mul_unitCircleCount_le P

end Erdos104Counts
