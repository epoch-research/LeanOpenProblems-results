import Submission.Counts

/-!
# Ordered pairs at distance two

An auxiliary counting bound, obtained from the fact that two distinct points in the
Euclidean plane have at most two common distance-two neighbors.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104Counts

noncomputable def distanceTwoPairs (P : Finset ℝ²) : Finset (ℝ² × ℝ²) := by
  classical
  exact (P ×ˢ P).filter (fun q => dist q.1 q.2 = 2)

/-- Two distinct centers have at most two common distance-two neighbors in `P`. -/
private theorem common_distance_two_card_le (P : Finset ℝ²) {a b : ℝ²} (hab : a ≠ b) :
    (P.filter (fun v => dist a v = 2 ∧ dist b v = 2)).card ≤ 2 := by
  classical
  by_contra h
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ :=
    Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge h)
  let sa : Sphere ℝ² := ⟨a, 2⟩
  let sb : Sphere ℝ² := ⟨b, 2⟩
  have hmem {v : ℝ²}
      (hv : v ∈ P.filter (fun v => dist a v = 2 ∧ dist b v = 2)) :
      v ∈ sa ∧ v ∈ sb := by
    obtain ⟨_, hva, hvb⟩ := Finset.mem_filter.mp hv
    exact ⟨mem_sphere'.mpr hva, mem_sphere'.mpr hvb⟩
  have heq : sa = sb := sphere_eq_of_three_mem hxy hxz hyz
    (hmem hx).1 (hmem hy).1 (hmem hz).1
    (hmem hx).2 (hmem hy).2 (hmem hz).2
  exact hab (congrArg Sphere.center heq)

/-- The square of the number of ordered distance-two pairs is at most `3 |P|³`. -/
theorem distanceTwoPairs_card_sq_le (P : Finset ℝ²) :
    (distanceTwoPairs P).card ^ 2 ≤ 3 * P.card ^ 3 := by
  classical
  let d : ℝ² → ℕ := fun v => (P.filter (fun a => dist a v = 2)).card
  let c : ℝ² → ℝ² → ℕ := fun a b =>
    (P.filter (fun v => dist a v = 2 ∧ dist b v = 2)).card
  have hcard : (distanceTwoPairs P).card = ∑ v ∈ P, d v := by
    simp only [distanceTwoPairs, d, Finset.card_filter, Finset.sum_product_right]
  -- Count ordered length-two walks, first by their middle vertex and then by endpoints.
  have hwalks : (∑ v ∈ P, d v ^ 2) = ∑ a ∈ P, ∑ b ∈ P, c a b := by
    calc
      (∑ v ∈ P, d v ^ 2) =
          ∑ v ∈ P, ((P ×ˢ P).filter
            (fun q => dist q.1 v = 2 ∧ dist q.2 v = 2)).card := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [Finset.filter_product (fun a : ℝ² => dist a v = 2)
          (fun b : ℝ² => dist b v = 2), Finset.card_product]
        exact pow_two (d v)
      _ = ∑ q ∈ P ×ˢ P, c q.1 q.2 := by
        exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun v (q : ℝ² × ℝ²) => dist q.1 v = 2 ∧ dist q.2 v = 2)
      _ = ∑ a ∈ P, ∑ b ∈ P, c a b := Finset.sum_product ..
  have hc (a b : ℝ²) : c a b ≤ (if a = b then P.card else 0) + 2 := by
    by_cases hab : a = b
    · subst b
      exact (Finset.card_filter_le P _).trans (by simp)
    · simpa only [if_neg hab, zero_add] using common_distance_two_card_le P hab
  have hrow (a : ℝ²) (ha : a ∈ P) :
      (∑ b ∈ P, c a b) ≤ P.card + 2 * P.card := by
    calc
      (∑ b ∈ P, c a b) ≤ ∑ b ∈ P, ((if a = b then P.card else 0) + 2) :=
        Finset.sum_le_sum (fun b _ => hc a b)
      _ = P.card + 2 * P.card := by
        simp [Finset.sum_add_distrib, ha, Nat.mul_comm]
  have hsquares : (∑ v ∈ P, d v ^ 2) ≤ 3 * P.card ^ 2 := by
    rw [hwalks]
    calc
      (∑ a ∈ P, ∑ b ∈ P, c a b) ≤ ∑ a ∈ P, (P.card + 2 * P.card) :=
        Finset.sum_le_sum hrow
      _ = 3 * P.card ^ 2 := by simp; ring
  have hcauchy : (∑ v ∈ P, d v) ^ 2 ≤ P.card * ∑ v ∈ P, d v ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℕ)) d
  rw [hcard]
  calc
    (∑ v ∈ P, d v) ^ 2 ≤ P.card * ∑ v ∈ P, d v ^ 2 := hcauchy
    _ ≤ P.card * (3 * P.card ^ 2) := Nat.mul_le_mul_left _ hsquares
    _ = 3 * P.card ^ 3 := by ring

end Erdos104Counts
