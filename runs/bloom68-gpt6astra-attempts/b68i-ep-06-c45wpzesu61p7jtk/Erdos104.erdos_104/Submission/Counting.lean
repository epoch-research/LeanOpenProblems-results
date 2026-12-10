import FormalConjecturesUtil

/-!
# Elementary bounds for unit circles through points of a finite planar set

These are finite-configuration counting bounds, not the little-o estimate in
Erdős problem 104. This file deliberately does not import `Submission.Spec`.
-/

namespace UnitCircleBounds

open EuclideanGeometry

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Two distinct planar points lie on at most two unit circles; in particular,
the set of those circles is finite. -/
theorem unit_circles_through_pair_finite_and_ncard_le_two
    (p q : E2) (hpq : p ≠ q) :
    {s : Sphere E2 | s.radius = 1 ∧ p ∈ s ∧ q ∈ s}.Finite ∧
      {s : Sphere E2 | s.radius = 1 ∧ p ∈ s ∧ q ∈ s}.ncard ≤ 2 := by
  classical
  let T : Set (Sphere E2) := {s | s.radius = 1 ∧ p ∈ s ∧ q ∈ s}
  change T.Finite ∧ T.ncard ≤ 2
  by_cases hT : T.Subsingleton
  · refine ⟨hT.finite, le_trans ((Set.ncard_le_one hT.finite).2 ?_) (by decide)⟩
    intro s hs t ht
    exact hT hs ht
  · obtain ⟨s, hs, t, ht, hst⟩ := Set.not_subsingleton_iff.mp hT
    have hcent : s.center ≠ t.center := by
      intro h
      exact hst (Sphere.ext h (hs.1.trans ht.1.symm))
    have hsub : T ⊆ {s, t} := by
      intro u hu
      have hc : u.center = s.center ∨ u.center = t.center :=
        eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (V := E2) (by simp [E2])
          hpq hcent
          ((mem_sphere'.1 hs.2.1).trans hs.1)
          ((mem_sphere'.1 ht.2.1).trans ht.1)
          ((mem_sphere'.1 hu.2.1).trans hu.1)
          ((mem_sphere'.1 hs.2.2).trans hs.1)
          ((mem_sphere'.1 ht.2.2).trans ht.1)
          ((mem_sphere'.1 hu.2.2).trans hu.1)
      rcases hc with hc | hc
      · exact Or.inl (Sphere.ext hc (hu.1.trans hs.1.symm))
      · exact Or.inr (Sphere.ext hc (hu.1.trans ht.1.symm))
    refine ⟨(Set.toFinite ({s, t} : Set (Sphere E2))).subset hsub, ?_⟩
    calc
      T.ncard ≤ ({s, t} : Set (Sphere E2)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite ({s, t} : Set (Sphere E2)))
      _ = 2 := Set.ncard_pair hst

/-- Finiteness of the unit circles containing two specified distinct points. -/
theorem unit_circles_through_pair_finite (p q : E2) (hpq : p ≠ q) :
    {s : Sphere E2 | s.radius = 1 ∧ p ∈ s ∧ q ∈ s}.Finite :=
  (unit_circles_through_pair_finite_and_ncard_le_two p q hpq).1

/-- The pair-support bound used in double counting. -/
theorem unit_circles_through_pair_ncard_le_two (p q : E2) (hpq : p ≠ q) :
    {s : Sphere E2 | s.radius = 1 ∧ p ∈ s ∧ q ∈ s}.ncard ≤ 2 :=
  (unit_circles_through_pair_finite_and_ncard_le_two p q hpq).2

/-- There are finitely many unit circles containing at least three points of `P`. -/
theorem unit_circles_finite (P : Finset E2) :
    {s : Sphere E2 | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set E2) | p ∈ s}.ncard}.Finite := by
  classical
  let T : E2 × E2 → Set (Sphere E2) :=
    fun x => {s | s.radius = 1 ∧ x.1 ∈ s ∧ x.2 ∈ s}
  have hfinite : (⋃ x ∈ (P.offDiag : Set (E2 × E2)), T x).Finite :=
    P.offDiag.finite_toSet.biUnion fun x hx =>
      unit_circles_through_pair_finite x.1 x.2 (Finset.mem_offDiag.mp hx).2.2
  refine hfinite.subset ?_
  intro s hs
  have hpts : {p ∈ (P : Set E2) | p ∈ s}.Finite :=
    P.finite_toSet.subset fun _ hp => hp.1
  obtain ⟨p, hp, q, hq, hpq⟩ :=
    (Set.one_lt_ncard hpts).mp (lt_of_lt_of_le (by decide : (1 : ℕ) < 3) hs.2)
  exact Set.mem_iUnion.2 ⟨(p, q), Set.mem_iUnion.2
    ⟨Finset.mem_offDiag.mpr ⟨hp.1, hq.1, hpq⟩, hs.1, hp.2, hq.2⟩⟩

/-- Double counting ordered pairs of distinct points gives the elementary
quadratic bound `3 * number of circles ≤ n * (n - 1)`. -/
theorem three_mul_unit_circles_ncard_le (P : Finset E2) :
    3 * {s : Sphere E2 | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set E2) | p ∈ s}.ncard}.ncard ≤
      P.card * (P.card - 1) := by
  classical
  let S : Set (Sphere E2) := {s | s.radius = 1 ∧
    3 ≤ {p ∈ (P : Set E2) | p ∈ s}.ncard}
  have hS : S.Finite := unit_circles_finite P
  let C := hS.toFinset
  let R : Sphere E2 → E2 × E2 → Prop := fun s x => x.1 ∈ s ∧ x.2 ∈ s
  have hlower : ∀ s ∈ C, 6 ≤ (P.offDiag.bipartiteAbove R s).card := by
    intro s hs
    have hs' : s ∈ S := hS.mem_toFinset.mp hs
    have hthree : 3 ≤ (P.filter fun p => p ∈ s).card := by
      rw [← Set.ncard_coe_finset (P.filter fun p => p ∈ s), Finset.coe_filter]
      exact hs'.2
    have heq : P.offDiag.bipartiteAbove R s = (P.filter fun p => p ∈ s).offDiag := by
      ext x
      simp only [Finset.mem_bipartiteAbove, Finset.mem_offDiag, Finset.mem_filter, R]
      tauto
    rw [heq, Finset.offDiag_card]
    have hmul : 3 * (P.filter fun p => p ∈ s).card ≤
        (P.filter fun p => p ∈ s).card * (P.filter fun p => p ∈ s).card :=
      Nat.mul_le_mul_right _ hthree
    omega
  have hupper : ∀ x ∈ P.offDiag, (C.bipartiteBelow R x).card ≤ 2 := by
    intro x hx
    have hne := (Finset.mem_offDiag.mp hx).2.2
    have hsub : (C.bipartiteBelow R x : Set (Sphere E2)) ⊆
        {s : Sphere E2 | s.radius = 1 ∧ x.1 ∈ s ∧ x.2 ∈ s} := by
      intro s hs
      obtain ⟨hsC, hsR⟩ := (Finset.mem_bipartiteBelow R).mp hs
      exact ⟨(hS.mem_toFinset.mp hsC).1, hsR⟩
    calc
      (C.bipartiteBelow R x).card =
          (C.bipartiteBelow R x : Set (Sphere E2)).ncard :=
        (Set.ncard_coe_finset _).symm
      _ ≤ {s : Sphere E2 | s.radius = 1 ∧ x.1 ∈ s ∧ x.2 ∈ s}.ncard :=
        Set.ncard_le_ncard hsub (unit_circles_through_pair_finite x.1 x.2 hne)
      _ ≤ 2 := unit_circles_through_pair_ncard_le_two x.1 x.2 hne
  have hcount : C.card * 6 ≤ P.offDiag.card * 2 :=
    Finset.card_mul_le_card_mul R hlower hupper
  have hC : C.card = S.ncard := (Set.ncard_eq_toFinset_card S hS).symm
  rw [hC, Finset.offDiag_card, ← Nat.mul_sub_one] at hcount
  change 3 * S.ncard ≤ P.card * (P.card - 1)
  omega

/-- A weaker but convenient square bound. -/
theorem unit_circles_ncard_le_sq (P : Finset E2) :
    {s : Sphere E2 | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set E2) | p ∈ s}.ncard}.ncard ≤ P.card ^ 2 := by
  have h := three_mul_unit_circles_ncard_le P
  have hmul : P.card * (P.card - 1) ≤ P.card ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_left P.card (Nat.sub_le P.card 1)
  omega

end UnitCircleBounds

#print axioms UnitCircleBounds.unit_circles_through_pair_finite_and_ncard_le_two
#print axioms UnitCircleBounds.unit_circles_through_pair_finite
#print axioms UnitCircleBounds.unit_circles_through_pair_ncard_le_two
#print axioms UnitCircleBounds.unit_circles_finite
#print axioms UnitCircleBounds.three_mul_unit_circles_ncard_le
#print axioms UnitCircleBounds.unit_circles_ncard_le_sq
