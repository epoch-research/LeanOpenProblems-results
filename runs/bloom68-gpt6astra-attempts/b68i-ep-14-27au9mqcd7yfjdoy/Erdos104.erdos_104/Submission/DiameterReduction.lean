import Submission.DistancePairs
import Submission.AsymptoticReduction

/-!
# Removing circles with a diameter pair

The qualifying circles containing two input points at distance two contribute uniformly
little-o of the square of the number of inputs.  The original conjecture is therefore
equivalent to the same uniform assertion for the remaining circles.  This reduction
does not establish that remaining assertion.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104Counts

/-- Qualifying circles containing a diameter pair from the input configuration. -/
def diameterPairCircles (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  {s | s ∈ qualifyingCircles P ∧
    ∃ a ∈ P, ∃ b ∈ P, dist a b = 2 ∧ a ∈ s ∧ b ∈ s}

noncomputable def diameterPairCircleCount (P : Finset ℝ²) : ℕ :=
  (diameterPairCircles P).ncard

/-- The remaining count; in each of these circles no input pair is a diameter. -/
noncomputable def nonDiameterCircleCount (P : Finset ℝ²) : ℕ :=
  (qualifyingCircles P \ diameterPairCircles P).ncard

theorem diameterPairCircles_subset (P : Finset ℝ²) :
    diameterPairCircles P ⊆ qualifyingCircles P := fun _ hs => hs.1

theorem diameterPairCircles_finite (P : Finset ℝ²) :
    (diameterPairCircles P).Finite :=
  (qualifyingCircles_finite P).subset (diameterPairCircles_subset P)

/-- Two ordered diameter pairs can be charged to each circle, and each pair
belongs to at most two unit circles. -/
theorem diameterPairCircleCount_le_distanceTwoPairs (P : Finset ℝ²) :
    diameterPairCircleCount P ≤ (distanceTwoPairs P).card := by
  classical
  let C := (diameterPairCircles_finite P).toFinset
  let R : Sphere ℝ² → (ℝ² × ℝ²) → Prop := fun s q => q.1 ∈ s ∧ q.2 ∈ s
  have h := Finset.card_mul_le_card_mul R (s := C) (t := distanceTwoPairs P)
    (m := 2) (n := 2) ?_ ?_
  · have hcard : C.card = diameterPairCircleCount P :=
      (Set.ncard_eq_toFinset_card (diameterPairCircles P)
        (diameterPairCircles_finite P)).symm
    rw [hcard] at h
    omega
  · intro s hs
    obtain ⟨_, a, ha, b, hb, hab, has, hbs⟩ :=
      (diameterPairCircles_finite P).mem_toFinset.mp hs
    have hne : a ≠ b := by
      intro h
      simp [h] at hab
    have hprod : (a, b) ≠ (b, a) := fun h => hne (congrArg Prod.fst h)
    have hsub : ({(a, b), (b, a)} : Finset (ℝ² × ℝ²)) ⊆
        (distanceTwoPairs P).bipartiteAbove R s := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · simp [Finset.mem_bipartiteAbove, distanceTwoPairs, R, ha, hb, hab, has, hbs]
      · simp [Finset.mem_bipartiteAbove, distanceTwoPairs, R, ha, hb,
          dist_comm b a, hab, has, hbs]
    simpa [hprod] using Finset.card_le_card hsub
  · intro q hq
    have hdist : dist q.1 q.2 = 2 := (Finset.mem_filter.mp hq).2
    have hne : q.1 ≠ q.2 := by
      intro h
      simp [h] at hdist
    have hsub : (C.bipartiteBelow R q : Set (Sphere ℝ²)) ⊆
        unitCirclesThroughPair q.1 q.2 := by
      intro s hs
      obtain ⟨hsC, hsR⟩ := (Finset.mem_bipartiteBelow R).mp hs
      have hsQ := ((diameterPairCircles_finite P).mem_toFinset.mp hsC).1
      exact ⟨(mem_qualifyingCircles.mp hsQ).1, hsR⟩
    have hle := Set.ncard_le_ncard hsub (unitCirclesThroughPair_finite hne)
    rw [Set.ncard_coe_finset] at hle
    exact hle.trans (unitCirclesThroughPair_ncard_le_two hne)

/-- An elementary subquadratic bound, stated without square roots. -/
theorem diameterPairCircleCount_sq_le (P : Finset ℝ²) :
    diameterPairCircleCount P ^ 2 ≤ 3 * P.card ^ 3 :=
  (Nat.pow_le_pow_left (diameterPairCircleCount_le_distanceTwoPairs P) 2).trans
    (distanceTwoPairs_card_sq_le P)

/-- The diameter-pair exceptional class is uniformly little-o of `|P|²`. -/
theorem diameterPairCircleCount_uniform_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ P : Finset ℝ², N ≤ P.card →
      (diameterPairCircleCount P : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / ε ^ 2)
  refine ⟨N, ?_⟩
  intro P hP
  have hn : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hnN : (N : ℝ) ≤ P.card := Nat.cast_le.mpr hP
  have hlarge : 3 ≤ ε ^ 2 * (P.card : ℝ) := by
    have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp (hN.trans_le hnN)
    nlinarith
  have hsq : (diameterPairCircleCount P : ℝ) ^ 2 ≤ 3 * (P.card : ℝ) ^ 3 := by
    exact_mod_cast diameterPairCircleCount_sq_le P
  have hsq' : (diameterPairCircleCount P : ℝ) ^ 2 ≤
      (ε * (P.card : ℝ) ^ 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hlarge (pow_nonneg hn 3)
    nlinarith
  exact (sq_le_sq₀ (Nat.cast_nonneg _) (mul_nonneg hε.le (sq_nonneg _))).mp hsq'

/-- Exact decomposition, so that removing the exceptional class loses no circles. -/
theorem nonDiameterCircleCount_add_diameterPairCircleCount (P : Finset ℝ²) :
    nonDiameterCircleCount P + diameterPairCircleCount P = unitCircleCount P :=
  Set.ncard_sdiff_add_ncard_of_subset (diameterPairCircles_subset P)
    (qualifyingCircles_finite P)

/-- Only the no-diameter-witness class remains in the original little-o problem. -/
theorem maxUnitCircleCount_isLittleO_iff_nonDiameter :
    (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[Filter.atTop]
        (fun n : ℕ => (n : ℝ) ^ 2) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ²,
        N ≤ P.card → (nonDiameterCircleCount P : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  rw [maxUnitCircleCount_isLittleO_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun P hP => ?_⟩
    have hle : nonDiameterCircleCount P ≤ unitCircleCount P := by
      have := nonDiameterCircleCount_add_diameterPairCircleCount P
      omega
    exact (Nat.cast_le.mpr hle).trans (hN P hP)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
    obtain ⟨K, hK⟩ := diameterPairCircleCount_uniform_bound (ε / 2) (by positivity)
    refine ⟨max N K, fun P hP => ?_⟩
    have hn := hN P ((le_max_left N K).trans hP)
    have hk := hK P ((le_max_right N K).trans hP)
    have heq : (nonDiameterCircleCount P : ℝ) + diameterPairCircleCount P =
        unitCircleCount P := by
      exact_mod_cast nonDiameterCircleCount_add_diameterPairCircleCount P
    linarith

end Erdos104Counts
