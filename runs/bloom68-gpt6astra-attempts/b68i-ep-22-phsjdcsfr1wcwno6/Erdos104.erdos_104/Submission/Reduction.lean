import Submission.Counting

/-!
# Reduction to circles of bounded richness

The elementary pair bound makes the contribution of circles with a sufficiently
large fixed richness threshold arbitrarily small on the quadratic scale. Thus a
uniform subquadratic bound for each bounded-richness range would suffice for the
conjecture. No such bound is assumed or proved here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104.Counting

/-- Unit circles containing at least three but fewer than `k` selected points. -/
noncomputable def boundedRichThreeCount (P : Finset ℝ²) (k : ℕ) : ℕ :=
  (richUnitSpheres P 3 \ richUnitSpheres P k).ncard

/-- The set difference is exactly the stated geometric richness interval. -/
theorem boundedRichThreeCount_eq (P : Finset ℝ²) (k : ℕ) :
    boundedRichThreeCount P k =
      Set.ncard {s : Sphere ℝ² | s.radius = 1 ∧
        3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard ∧
        {p ∈ (P : Set ℝ²) | p ∈ s}.ncard < k} := by
  unfold boundedRichThreeCount
  congr 1
  ext s
  simp only [richUnitSpheres, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hr, h3⟩, hnot⟩
    exact ⟨hr, h3, lt_of_not_ge (fun hk => hnot ⟨hr, hk⟩)⟩
  · rintro ⟨hr, h3, hk⟩
    exact ⟨⟨hr, h3⟩, fun h => (not_le_of_gt hk) h.2⟩

/-- A uniform subquadratic estimate for a count attached to a finite point set. -/
def UniformSubquadratic (f : Finset ℝ² → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℝ², N ≤ P.card →
    (f P : ℝ) ≤ ε * (P.card : ℝ) ^ 2

/-- The bounded-richness count never exceeds the full three-rich count. -/
theorem boundedRichThreeCount_le (P : Finset ℝ²) (k : ℕ) :
    boundedRichThreeCount P k ≤ richThreeCount P :=
  Set.ncard_le_ncard Set.sdiff_subset (richUnitSpheres_finite P le_rfl)

/-- Splitting at a threshold partitions the finite set of qualifying circles. -/
theorem boundedRichThreeCount_add_tail (P : Finset ℝ²) {k : ℕ} (hk : 3 ≤ k) :
    boundedRichThreeCount P k + (richUnitSpheres P k).ncard = richThreeCount P :=
  Set.ncard_sdiff_add_ncard_of_subset (richUnitSpheres_antitone_threshold P hk)
    (richUnitSpheres_finite P le_rfl)

/-- A convenient weakened form of the general pair bound. -/
theorem richness_mul_count_le_sq (P : Finset ℝ²) {k : ℕ} (hk : 3 ≤ k) :
    k * (richUnitSpheres P k).ncard ≤ P.card ^ 2 := by
  have hchoose : k ≤ k.choose 2 := by
    cases k with
    | zero => omega
    | succ j =>
      have hj : 0 < j.choose 2 := Nat.choose_pos (by omega)
      simpa only [Nat.choose_succ_succ, Nat.choose_one_right] using
        (show j + 1 ≤ j + j.choose 2 by omega)
  calc
    k * (richUnitSpheres P k).ncard ≤
        k.choose 2 * (richUnitSpheres P k).ncard :=
      Nat.mul_le_mul_right _ hchoose
    _ ≤ 2 * P.card.choose 2 := richUnitSpheres_pair_bound P k
    _ = (P.card * (P.card - 1) / 2) * 2 := by
      rw [Nat.choose_two_right, mul_comm]
    _ ≤ P.card * (P.card - 1) := Nat.div_mul_le_self _ _
    _ ≤ P.card * P.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = P.card ^ 2 := by ring

/-- At a sufficiently large fixed richness threshold, the tail is uniformly
small compared with the square of the number of selected points. -/
theorem exists_small_richness_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 3 ≤ k ∧ ∀ P : Finset ℝ²,
      ((richUnitSpheres P k).ncard : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (3 : ℝ) (1 / ε))
  have hk3 : 3 ≤ k := by
    exact_mod_cast (le_max_left (3 : ℝ) (1 / ε)).trans hk.le
  have hkε : (1 : ℝ) ≤ ε * (k : ℝ) := by
    have h := (div_lt_iff₀ hε).mp ((le_max_right (3 : ℝ) (1 / ε)).trans_lt hk)
    simpa only [mul_comm] using h.le
  refine ⟨k, hk3, fun P => ?_⟩
  have hbound : (k : ℝ) * ((richUnitSpheres P k).ncard : ℝ) ≤
      (P.card : ℝ) ^ 2 := by
    exact_mod_cast richness_mul_count_le_sq P hk3
  calc
    ((richUnitSpheres P k).ncard : ℝ) = 1 * ((richUnitSpheres P k).ncard : ℝ) :=
      (one_mul _).symm
    _ ≤ (ε * (k : ℝ)) * ((richUnitSpheres P k).ncard : ℝ) :=
      mul_le_mul_of_nonneg_right hkε (Nat.cast_nonneg _)
    _ = ε * ((k : ℝ) * ((richUnitSpheres P k).ncard : ℝ)) := by ring
    _ ≤ ε * (P.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hbound hε.le

/-- The desired uniform estimate is equivalent to proving it separately for
all fixed bounded-richness ranges. The right side remains a hypothesis. -/
theorem uniformSubquadratic_iff_boundedRichness :
    UniformSubquadratic richThreeCount ↔
      ∀ k : ℕ, UniformSubquadratic (fun P => boundedRichThreeCount P k) := by
  constructor
  · intro h k ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun P hP => ?_⟩
    exact (Nat.cast_le.mpr (boundedRichThreeCount_le P k)).trans (hN P hP)
  · intro h ε hε
    obtain ⟨k, hk, htail⟩ := exists_small_richness_tail (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := h k (ε / 2) (half_pos hε)
    refine ⟨N, fun P hP => ?_⟩
    have hsplit : (boundedRichThreeCount P k : ℝ) +
        ((richUnitSpheres P k).ncard : ℝ) = (richThreeCount P : ℝ) := by
      exact_mod_cast boundedRichThreeCount_add_tail P hk
    have hlower := hN P hP
    have hupper := htail P
    nlinarith

end Erdos104.Counting
