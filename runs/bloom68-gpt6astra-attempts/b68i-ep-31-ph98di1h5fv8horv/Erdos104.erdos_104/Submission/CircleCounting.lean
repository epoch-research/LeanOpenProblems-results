import FormalConjecturesUtil

/-!
# Elementary quadratic bound for unit circles

Three distinct points determine at most one sphere in the Euclidean plane.
For a finite point set, double counting circles and ordered pairs of distinct
points gives `3 * M ≤ n * (n - 1)` for the number `M` of unit circles containing
at least three of the `n` points.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104Aux

/-- Three distinct points determine at most one sphere in the plane. -/
theorem sphere_eq_of_three_mem {s t : Sphere ℝ²} {p q r : ℝ²}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hps : p ∈ s) (hqs : q ∈ s) (hrs : r ∈ s)
    (hpt : p ∈ t) (hqt : q ∈ t) (hrt : r ∈ t) : s = t := by
  by_contra hst
  rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (V := ℝ²)
    (by simp) hst hpq hps hqs hrs hpt hqt hrt with h | h
  · exact hpr h.symm
  · exact hqr h.symm

/-- At most two unit spheres can contain a given pair of distinct points. -/
theorem unit_sphere_eq_or_eq_of_mem_pair {p q : ℝ²} (hpq : p ≠ q)
    {s t u : Sphere ℝ²} (hs : s.radius = 1) (ht : t.radius = 1)
    (hu : u.radius = 1) (hst : s ≠ t)
    (hps : p ∈ s) (hqs : q ∈ s) (hpt : p ∈ t) (hqt : q ∈ t)
    (hpu : p ∈ u) (hqu : q ∈ u) : u = s ∨ u = t := by
  have hcenters : s.center ≠ t.center :=
    (Sphere.center_ne_iff_ne_of_mem hps hpt).2 hst
  have h := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (V := ℝ²)
    (by simp) hpq hcenters
    ((mem_sphere'.1 hps).trans hs) ((mem_sphere'.1 hpt).trans ht)
    ((mem_sphere'.1 hpu).trans hu) ((mem_sphere'.1 hqs).trans hs)
    ((mem_sphere'.1 hqt).trans ht) ((mem_sphere'.1 hqu).trans hu)
  exact h.imp (fun h => Sphere.ext h (hu.trans hs.symm))
    (fun h => Sphere.ext h (hu.trans ht.symm))

/-- The unit spheres containing at least three points of a finite set form a finite set. -/
theorem finite_qualifying_spheres (P : Finset ℝ²) :
    {s : Sphere ℝ² | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}.Finite := by
  refine Set.Finite.of_injOn
    (f := fun s : Sphere ℝ² => {p ∈ (P : Set ℝ²) | p ∈ s})
    (t := 𝒫 (P : Set ℝ²)) ?_ ?_ P.finite_toSet.powerset
  · intro s hs p hp
    exact hp.1
  · intro s hs t ht hst
    have hfinite : {p ∈ (P : Set ℝ²) | p ∈ s}.Finite :=
      P.finite_toSet.subset (fun _ hp => hp.1)
    obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ :=
      (Set.two_lt_ncard_iff hfinite).1 (Nat.lt_of_succ_le hs.2)
    have hpt : p ∈ t := ((Set.ext_iff.mp hst p).mp hp).2
    have hqt : q ∈ t := ((Set.ext_iff.mp hst q).mp hq).2
    have hrt : r ∈ t := ((Set.ext_iff.mp hst r).mp hr).2
    exact sphere_eq_of_three_mem hpq hpr hqr hp.2 hq.2 hr.2 hpt hqt hrt

/-- Double counting ordered pairs on unit circles gives the elementary quadratic bound. -/
theorem three_mul_ncard_qualifying_spheres_le (P : Finset ℝ²) :
    3 * Set.ncard {s : Sphere ℝ² | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} ≤ P.card * (P.card - 1) := by
  classical
  let C := (finite_qualifying_spheres P).toFinset
  let R : Sphere ℝ² → ℝ² × ℝ² → Prop := fun s e => e.1 ∈ s ∧ e.2 ∈ s
  have lower : ∀ s ∈ C, 6 ≤ (P.offDiag.bipartiteAbove R s).card := by
    intro s hs
    have hs' := (finite_qualifying_spheres P).mem_toFinset.1 hs
    have hfinite : {p ∈ (P : Set ℝ²) | p ∈ s}.Finite :=
      P.finite_toSet.subset (fun _ hp => hp.1)
    obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ :=
      (Set.two_lt_ncard_iff hfinite).1 (Nat.lt_of_succ_le hs'.2)
    have hsub : ({p, q, r} : Finset ℝ²).offDiag ⊆ P.offDiag.bipartiteAbove R s := by
      intro e he
      rcases Finset.mem_offDiag.1 he with ⟨he₁, he₂, hne⟩
      have hmem : ∀ x ∈ ({p, q, r} : Finset ℝ²), x ∈ P ∧ x ∈ s := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hp
        · exact hq
        · exact hr
      exact (Finset.mem_bipartiteAbove R).2
        ⟨Finset.mem_offDiag.2 ⟨(hmem _ he₁).1, (hmem _ he₂).1, hne⟩,
          (hmem _ he₁).2, (hmem _ he₂).2⟩
    have hcard : ({p, q, r} : Finset ℝ²).card = 3 := by
      simp [hpq, hpr, hqr]
    simpa [Finset.offDiag_card, hcard] using Finset.card_le_card hsub
  have upper : ∀ e ∈ P.offDiag, (C.bipartiteBelow R e).card ≤ 2 := by
    intro e he
    have hne := (Finset.mem_offDiag.1 he).2.2
    by_contra h
    obtain ⟨s, t, u, hs, ht, hu, hst, hsu, htu⟩ :=
      Finset.two_lt_card_iff.1 (by omega : 2 < (C.bipartiteBelow R e).card)
    rcases (Finset.mem_bipartiteBelow R).1 hs with ⟨hsC, hps, hqs⟩
    rcases (Finset.mem_bipartiteBelow R).1 ht with ⟨htC, hpt, hqt⟩
    rcases (Finset.mem_bipartiteBelow R).1 hu with ⟨huC, hpu, hqu⟩
    have hsrad := ((finite_qualifying_spheres P).mem_toFinset.1 hsC).1
    have htrad := ((finite_qualifying_spheres P).mem_toFinset.1 htC).1
    have hurad := ((finite_qualifying_spheres P).mem_toFinset.1 huC).1
    rcases unit_sphere_eq_or_eq_of_mem_pair hne hsrad htrad hurad hst
      hps hqs hpt hqt hpu hqu with h | h
    · exact hsu h.symm
    · exact htu h.symm
  have hcount := Finset.card_mul_le_card_mul R lower upper
  have hC : C.card = Set.ncard {s : Sphere ℝ² | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} := by
    exact (Set.ncard_eq_toFinset_card _ (finite_qualifying_spheres P)).symm
  rw [hC, Finset.offDiag_card, ← Nat.mul_sub_one] at hcount
  omega

/-- In particular, the number of qualifying unit circles is bounded by the square of the point count. -/
theorem ncard_qualifying_spheres_le_sq (P : Finset ℝ²) :
    Set.ncard {s : Sphere ℝ² | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard} ≤ P.card ^ 2 := by
  have h := three_mul_ncard_qualifying_spheres_le P
  have hle : P.card * (P.card - 1) ≤ P.card ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left P.card (Nat.sub_le P.card 1)
  omega

end Erdos104Aux
