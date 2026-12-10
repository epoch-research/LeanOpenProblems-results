import Submission.Counts

/-!
# The high-multiplicity tail

A pair-incidence bound for qualifying unit circles with at least `k` input points.
It controls the tail as `k` increases, but does not prove the original assertion,
which also counts circles having exactly three input points.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104Counts

/-- Qualifying circles with the additional richness threshold `k`. -/
def richCircles (P : Finset ℝ²) (k : ℕ) : Set (Sphere ℝ²) :=
  {s | s ∈ qualifyingCircles P ∧ k ≤ (pointsOn P s).card}

theorem richCircles_finite (P : Finset ℝ²) (k : ℕ) : (richCircles P k).Finite :=
  (qualifyingCircles_finite P).subset (fun _ hs => hs.1)

/-- Each circle contributes at least `k choose 2` pairs and each pair is used at most twice. -/
theorem richCircles_pair_bound (P : Finset ℝ²) (k : ℕ) :
    k.choose 2 * (richCircles P k).ncard ≤ 2 * P.card.choose 2 := by
  classical
  let C := (richCircles_finite P k).toFinset
  let R : Sphere ℝ² → Finset ℝ² → Prop := fun s T => ∀ p ∈ T, p ∈ s
  have h := Finset.card_mul_le_card_mul R (s := C) (t := P.powersetCard 2)
    (m := k.choose 2) (n := 2) ?_ ?_
  · have hcard : C.card = (richCircles P k).ncard :=
      (Set.ncard_eq_toFinset_card _ (richCircles_finite P k)).symm
    simpa only [hcard, Finset.card_powersetCard, Nat.mul_comm] using h
  · intro s hs
    have hsK := ((richCircles_finite P k).mem_toFinset.mp hs).2
    change k.choose 2 ≤ ((P.powersetCard 2).filter (fun T => ∀ p ∈ T, p ∈ s)).card
    rw [filter_powersetCard_eq, Finset.card_powersetCard]
    exact Nat.choose_le_choose 2 hsK
  · intro T hT
    obtain ⟨a, b, hab, hTab⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hT).2
    have hsub : (C.bipartiteBelow R T : Set (Sphere ℝ²)) ⊆ unitCirclesThroughPair a b := by
      intro s hs
      obtain ⟨hsC, hsT⟩ := (Finset.mem_bipartiteBelow R).mp hs
      have hsQ := ((richCircles_finite P k).mem_toFinset.mp hsC).1
      refine ⟨(mem_qualifyingCircles.mp hsQ).1, hsT a ?_, hsT b ?_⟩ <;> simp [hTab]
    have hle := Set.ncard_le_ncard hsub (unitCirclesThroughPair_finite hab)
    rw [Set.ncard_coe_finset] at hle
    exact hle.trans (unitCirclesThroughPair_ncard_le_two hab)

/-- A convenient squared-cardinality form of the tail estimate. -/
theorem richCircles_pair_bound_sq (P : Finset ℝ²) (k : ℕ) :
    k.choose 2 * (richCircles P k).ncard ≤ P.card ^ 2 := by
  calc
    k.choose 2 * (richCircles P k).ncard ≤ 2 * P.card.choose 2 :=
      richCircles_pair_bound P k
    _ ≤ P.card * (P.card - 1) := by
      rw [Nat.choose_two_right, Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    _ ≤ P.card * P.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = P.card ^ 2 := (pow_two _).symm

/-- The tail is at most `ε |P|²` whenever the chosen threshold satisfies
`1 ≤ ε * (k choose 2)`. This condition cannot be imposed at `k = 3` for arbitrarily small ε. -/
theorem richCircles_epsilon_bound (P : Finset ℝ²) (k : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hk : 1 ≤ ε * (k.choose 2 : ℝ)) :
    ((richCircles P k).ncard : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  have hbound : (k.choose 2 : ℝ) * (richCircles P k).ncard ≤ (P.card : ℝ) ^ 2 := by
    exact_mod_cast richCircles_pair_bound_sq P k
  calc
    ((richCircles P k).ncard : ℝ) ≤
        (ε * (k.choose 2 : ℝ)) * (richCircles P k).ncard := by
      simpa using mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (richCircles P k).ncard)
    _ = ε * ((k.choose 2 : ℝ) * (richCircles P k).ncard) := by ring
    _ ≤ ε * (P.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hbound hε

end Erdos104Counts
