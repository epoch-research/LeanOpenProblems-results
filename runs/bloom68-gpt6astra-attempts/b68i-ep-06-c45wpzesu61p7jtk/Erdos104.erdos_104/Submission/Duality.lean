import Submission.Counting

/-!
# Duality for finite unit-circle arrangements

A point incident to three unit circles gives a unit circle through their three
centers. Distinct witness points give distinct circles. These lemmas justify
this dual counting step, but do not construct an asymptotic counterexample.
-/

namespace UnitCircleBounds

open EuclideanGeometry

/-- Qualifying circles are identified with their centers. -/
lemma rich_centers_eq_image (P : Finset E2) :
    {c : E2 | 3 ≤ {p ∈ (P : Set E2) | dist p c = 1}.ncard} =
      Sphere.center '' {s : Sphere E2 | s.radius = 1 ∧
        3 ≤ {p ∈ (P : Set E2) | p ∈ s}.ncard} := by
  ext c
  constructor
  · intro hc
    refine ⟨⟨c, 1⟩, ⟨rfl, ?_⟩, rfl⟩
    simpa only [Set.mem_ofPred_eq, mem_sphere] using hc
  · rintro ⟨s, hs, rfl⟩
    simpa only [Set.mem_ofPred_eq, mem_sphere, hs.1] using hs.2

/-- There are finitely many points at unit distance from three points of `P`. -/
lemma rich_centers_finite (P : Finset E2) :
    {c : E2 | 3 ≤ {p ∈ (P : Set E2) | dist p c = 1}.ncard}.Finite := by
  rw [rich_centers_eq_image]
  exact (unit_circles_finite P).image Sphere.center

/-- The center identification preserves the exact finite count. -/
lemma unit_circles_ncard_eq_rich_centers (P : Finset E2) :
    {s : Sphere E2 | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set E2) | p ∈ s}.ncard}.ncard =
    {c : E2 | 3 ≤ {p ∈ (P : Set E2) | dist p c = 1}.ncard}.ncard := by
  rw [rich_centers_eq_image]
  symm
  apply Set.InjOn.ncard_image
  intro s hs t ht h
  exact Sphere.ext h (hs.1.trans ht.1.symm)

/-- A finite set of rich witness points supplies a lower bound on the circle count. -/
lemma card_le_unit_circles_ncard_of_incidence (P Q : Finset E2)
    (h : ∀ q ∈ Q, 3 ≤ {p ∈ (P : Set E2) | dist p q = 1}.ncard) :
    Q.card ≤ {s : Sphere E2 | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set E2) | p ∈ s}.ncard}.ncard := by
  rw [unit_circles_ncard_eq_rich_centers, ← Set.ncard_coe_finset Q]
  exact Set.ncard_le_ncard h (rich_centers_finite P)

/-- An explicit three-distinct-centers version of the witness lower bound. -/
lemma card_le_unit_circles_ncard_of_three (P Q : Finset E2)
    (h : ∀ q ∈ Q, ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      dist q a = 1 ∧ dist q b = 1 ∧ dist q c = 1) :
    Q.card ≤ {s : Sphere E2 | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set E2) | p ∈ s}.ncard}.ncard := by
  apply card_le_unit_circles_ncard_of_incidence
  intro q hq
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hqa, hqb, hqc⟩ := h q hq
  have hfin : {p ∈ (P : Set E2) | dist p q = 1}.Finite :=
    P.finite_toSet.subset fun _ hp => hp.1
  apply Nat.succ_le_iff.mpr
  apply (Set.two_lt_ncard_iff hfin).mpr
  exact ⟨a, b, c, ⟨ha, by simpa only [dist_comm] using hqa⟩,
    ⟨hb, by simpa only [dist_comm] using hqb⟩,
    ⟨hc, by simpa only [dist_comm] using hqc⟩, hab, hac, hbc⟩

end UnitCircleBounds
