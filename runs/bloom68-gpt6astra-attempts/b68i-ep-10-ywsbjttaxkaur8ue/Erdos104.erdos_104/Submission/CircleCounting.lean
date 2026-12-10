import FormalConjecturesUtil

/-!
# An elementary bound for unit circles through three points

Double count incidences between qualifying unit circles and two-element subsets of the
point set. Each circle contributes at least three unordered pairs, and each pair belongs
to at most two unit circles. This is a quadratic bound, not the little-o estimate in
Erdős problem 104.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104Counting

/-- Three distinct points determine at most one circle in the Euclidean plane. -/
theorem sphere_eq_of_three_points {s t : Sphere ℝ²} {a b c : ℝ²}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (has : a ∈ s) (hbs : b ∈ s) (hcs : c ∈ s)
    (hat : a ∈ t) (hbt : b ∈ t) (hct : c ∈ t) : s = t := by
  by_contra hst
  have h := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (V := ℝ²) (P := ℝ²) (by simp) hst hab has hbs hcs hat hbt hct
  exact h.elim (Ne.symm hac) (Ne.symm hbc)

/-- There are only finitely many unit circles containing at least three points of `P`. -/
theorem qualifying_unit_circles_finite (P : Finset ℝ²) :
    {s : Sphere ℝ² | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}.Finite := by
  classical
  let S := {s : Sphere ℝ² | s.radius = 1 ∧
    3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}
  let f : Sphere ℝ² → Finset ℝ² := fun s => P.filter (fun p => p ∈ s)
  have hf (s : Sphere ℝ²) : {p ∈ (P : Set ℝ²) | p ∈ s}.ncard = (f s).card := by
    have hset : {p ∈ (P : Set ℝ²) | p ∈ s} = (f s : Set ℝ²) := by
      ext p
      simp [f]
    rw [hset, Set.ncard_coe_finset]
  have hmap : Set.MapsTo f S (P.powerset : Set (Finset ℝ²)) := by
    intro s _hs
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hinj : Set.InjOn f S := by
    intro s hs t _ht hst
    have hcard : 2 < (f s).card := by
      have h := hs.2
      rw [hf] at h
      omega
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hcard
    exact sphere_eq_of_three_points hab hac hbc
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
      (Finset.mem_filter.mp (hst ▸ ha)).2 (Finset.mem_filter.mp (hst ▸ hb)).2
      (Finset.mem_filter.mp (hst ▸ hc)).2
  exact Set.Finite.of_injOn hmap hinj P.powerset.finite_toSet

/-- If two distinct unit circles contain `a` and `b`, every other unit circle through
these two distinct points is one of those two circles. Apply the two-circle intersection
lemma to the centers, whose distances from both `a` and `b` are one. -/
theorem unit_circle_eq_or_eq_of_two_points {a b : ℝ²} {s t u : Sphere ℝ²}
    (hab : a ≠ b) (hst : s ≠ t)
    (hs : s.radius = 1) (ht : t.radius = 1) (hu : u.radius = 1)
    (has : a ∈ s) (hbs : b ∈ s) (hat : a ∈ t) (hbt : b ∈ t)
    (hau : a ∈ u) (hbu : b ∈ u) : u = s ∨ u = t := by
  have hcenters : s.center ≠ t.center :=
    (Sphere.center_ne_iff_ne_of_mem has hat).2 hst
  have h := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (V := ℝ²) (P := ℝ²) (by simp) hab hcenters
    ((mem_sphere'.mp has).trans hs) ((mem_sphere'.mp hat).trans ht)
    ((mem_sphere'.mp hau).trans hu) ((mem_sphere'.mp hbs).trans hs)
    ((mem_sphere'.mp hbt).trans ht) ((mem_sphere'.mp hbu).trans hu)
  exact h.elim
    (fun h => Or.inl (Sphere.ext h (hu.trans hs.symm)))
    (fun h => Or.inr (Sphere.ext h (hu.trans ht.symm)))

/-- A finite family of unit circles through two distinct points has at most two members. -/
theorem card_unit_circles_through_pair_le_two (C : Finset (Sphere ℝ²)) {a b : ℝ²}
    (hab : a ≠ b) (hC : ∀ s ∈ C, s.radius = 1 ∧ a ∈ s ∧ b ∈ s) :
    C.card ≤ 2 := by
  by_contra h
  obtain ⟨s, t, u, hs, ht, hu, hst, hsu, htu⟩ :=
    Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge h)
  have hs' := hC s hs
  have ht' := hC t ht
  have hu' := hC u hu
  have heq := unit_circle_eq_or_eq_of_two_points hab hst hs'.1 ht'.1 hu'.1
    hs'.2.1 hs'.2.2 ht'.2.1 ht'.2.2 hu'.2.1 hu'.2.2
  exact heq.elim (Ne.symm hsu) (Ne.symm htu)

/-- Pair-circle double counting: each qualifying circle contributes at least three
unordered pairs, whereas an unordered pair is on at most two unit circles. -/
theorem unit_circle_count_bound_choose (P : Finset ℝ²) :
    3 * Set.ncard {s : Sphere ℝ² | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} ≤ 2 * Nat.choose P.card 2 := by
  classical
  let S := {s : Sphere ℝ² | s.radius = 1 ∧
    3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}
  have hS : S.Finite := qualifying_unit_circles_finite P
  let C := hS.toFinset
  let r : Sphere ℝ² → Finset ℝ² → Prop := fun s Q => ∀ p ∈ Q, p ∈ s
  have hC (s : Sphere ℝ²) : s ∈ C ↔ s ∈ S := hS.mem_toFinset
  have hCcard : C.card = S.ncard := (Set.ncard_eq_toFinset_card S hS).symm
  have hlower : ∀ s ∈ C, 3 ≤ ((P.powersetCard 2).bipartiteAbove r s).card := by
    intro s hs
    have hthree : 3 ≤ (P.filter (fun p => p ∈ s)).card := by
      have h := ((hC s).mp hs).2
      have hset : {p ∈ (P : Set ℝ²) | p ∈ s} =
          (P.filter (fun p => p ∈ s) : Set ℝ²) := by
        ext p
        simp
      rwa [hset, Set.ncard_coe_finset] at h
    have hsub : (P.filter (fun p => p ∈ s)).powersetCard 2 ⊆
        (P.powersetCard 2).bipartiteAbove r s := by
      intro Q hQ
      obtain ⟨hQsub, hQcard⟩ := Finset.mem_powersetCard.mp hQ
      refine (Finset.mem_bipartiteAbove r).mpr ⟨Finset.mem_powersetCard.mpr
        ⟨hQsub.trans (Finset.filter_subset _ _), hQcard⟩, ?_⟩
      intro p hp
      exact (Finset.mem_filter.mp (hQsub hp)).2
    calc
      3 = Nat.choose 3 2 := by decide
      _ ≤ Nat.choose (P.filter (fun p => p ∈ s)).card 2 := Nat.choose_le_choose 2 hthree
      _ = ((P.filter (fun p => p ∈ s)).powersetCard 2).card :=
        (Finset.card_powersetCard 2 _).symm
      _ ≤ ((P.powersetCard 2).bipartiteAbove r s).card := Finset.card_le_card hsub
  have hupper : ∀ Q ∈ P.powersetCard 2, (C.bipartiteBelow r Q).card ≤ 2 := by
    intro Q hQ
    obtain ⟨a, b, hab, hQeq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hQ).2
    apply card_unit_circles_through_pair_le_two _ hab
    intro s hs
    obtain ⟨hsC, hsQ⟩ := (Finset.mem_bipartiteBelow r).mp hs
    refine ⟨((hC s).mp hsC).1, hsQ a ?_, hsQ b ?_⟩ <;> simp [hQeq]
  have h := Finset.card_mul_le_card_mul r hlower hupper
  change 3 * S.ncard ≤ 2 * Nat.choose P.card 2
  simpa only [hCcard, Finset.card_powersetCard, Nat.mul_comm] using h

/-- The elementary quadratic bound for unit circles containing at least three points
of a finite planar point set. This makes no asymptotic little-o claim. -/
theorem unit_circle_count_bound (P : Finset ℝ²) :
    3 * Set.ncard {s : Sphere ℝ² | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} ≤ P.card * (P.card - 1) := by
  calc
    _ ≤ 2 * Nat.choose P.card 2 := unit_circle_count_bound_choose P
    _ = P.card * (P.card - 1) := by
      simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_comm] using
        (Nat.descFactorial_eq_factorial_mul_choose P.card 2).symm

end Erdos104Counting
