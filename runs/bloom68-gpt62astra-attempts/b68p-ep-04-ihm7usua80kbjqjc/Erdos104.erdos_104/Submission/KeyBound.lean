import Submission.SupportWeights
import Submission.WitnessKeys
import Submission.ExactThree

/-! # Counting circles hit by displacement–witness pairs

The support sizes associated with a template have bounded pairwise intersections;
the ordered pairs of support labels have bounded multiplicity. Together these
properties control the count even when the prescribed keys depend on the point set.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104.WitnessKeys

/-- A bound at any square scale majorizing the point count. -/
theorem hit_ncard_le (J : Finset (ℝ² × ℝ²)) (P : Finset ℝ²) (t : ℕ)
    (ht : 0 < t) (hn : P.card ≤ t ^ 2) : (hit J P).ncard ≤ (6 * J.card + 4 * t ^ 2) * t := by
  refine (hit_ncard_le_sum_min J P).trans ?_
  apply (SupportWeights.sum_min_le (templates J) P (neighbors P) Template.source Template.target
    t ht hn (neighbors_subset P) (fun _ _ h ↦ card_neighbors_inter_le_two P h)
    (card_templates_fiber_le_two J)).trans
  exact Nat.mul_le_mul_right t (by have := card_templates_le J; omega)

/-- `O((|J|+n)√n)` with no restrictions on the vectors or the witnesses in `J`. -/
theorem hit_ncard_le_sqrt (J : Finset (ℝ² × ℝ²)) (P : Finset ℝ²) :
    (hit J P).ncard ≤ (12 * J.card + 32 * P.card) * Nat.sqrt P.card := by
  by_cases h : P.card = 0
  · have hP := Finset.card_eq_zero.mp h
    subst P
    have : hit J ∅ = ∅ := by ext; simp
    simp [this]
  let a := Nat.sqrt P.card
  have ha : 0 < a := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero h)
  have ht : a + 1 ≤ 2 * a := by omega
  have ht2 : (a + 1) ^ 2 ≤ 4 * P.card := calc
    _ ≤ (2 * a) ^ 2 := Nat.pow_le_pow_left ht _
    _ = 4 * a ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
  calc
    _ ≤ (6 * J.card + 4 * (a + 1) ^ 2) * (a + 1) :=
      hit_ncard_le J P _ (Nat.succ_pos _) (Nat.lt_succ_sqrt' _).le
    _ ≤ (6 * J.card + 4 * (4 * P.card)) * (2 * a) := by gcongr
    _ = _ := by change _ = _ * a; ring

/-- A linear-size, configuration-dependent key list hits uniformly `o(n²)` circles. -/
theorem uniform_hit (d k : ℕ) : ∃ N : ℕ, ∀ (P : Finset ℝ²) (J : Finset (ℝ² × ℝ²)),
    N ≤ P.card → J.card ≤ d * P.card → k * (hit J P).ncard ≤ P.card ^ 2 := by
  refine ⟨(k * (12 * d + 32)) ^ 2, fun P J hn hJ ↦ ?_⟩
  have ha := Nat.le_sqrt'.mpr hn
  calc
    _ ≤ k * ((12 * J.card + 32 * P.card) * Nat.sqrt P.card) :=
      Nat.mul_le_mul_left _ (hit_ncard_le_sqrt J P)
    _ ≤ k * ((12 * (d * P.card) + 32 * P.card) * Nat.sqrt P.card) := by gcongr
    _ = P.card * (k * (12 * d + 32) * Nat.sqrt P.card) := by ring
    _ ≤ P.card * (Nat.sqrt P.card * Nat.sqrt P.card) := by gcongr
    _ ≤ P.card ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sqrt_le _)

/-- An exact-three circle surviving removal of all hits. -/
abbrev remainder (J : Finset (ℝ² × ℝ²)) (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  ExactThree.exactThreeCircles P \ hit J P

/-- Failure of the exact-three bound produces large point sets with many circles left
simultaneously for every linear-size key list. -/
theorem dense_remainder_of_not_uniform
    (hbad : ¬∀ k : ℕ, ∃ N : ℕ, ∀ P : Finset ℝ²,
      N ≤ P.card → k * ExactThree.exactThreeCount P ≤ P.card ^ 2) :
    ∃ K : ℕ, 0 < K ∧ ∀ d N : ℕ, ∃ P : Finset ℝ², N ≤ P.card ∧
      ∀ J : Finset (ℝ² × ℝ²), J.card ≤ d * P.card → P.card ^ 2 < K * (remainder J P).ncard := by
  push Not at hbad
  obtain ⟨k, hk⟩ := hbad
  have hkpos : 0 < k := by
    obtain ⟨P, _, hP⟩ := hk 1
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hP
  refine ⟨2 * k, by positivity, fun d N ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := uniform_hit d (2 * k)
  obtain ⟨P, hlarge, hP⟩ := hk (max N N₀)
  obtain ⟨hn, hn₀⟩ := max_le_iff.mp hlarge
  refine ⟨P, hn, fun J hJ ↦ ?_⟩
  have hlo : k * ExactThree.exactThreeCount P ≤
      k * (remainder J P).ncard + k * (hit J P).ncard := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left k (Set.ncard_le_ncard_sdiff_add_ncard _ _ (hit_finite J P))
  have hrem := hN₀ P J hn₀ hJ
  rw [mul_assoc] at hrem ⊢
  omega

end Erdos104.WitnessKeys
