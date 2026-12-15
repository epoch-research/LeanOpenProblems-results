import Submission.GPY.CombinedAsymptoticErrors

/-!
# Finite GPY moment decomposition for combined weights

The detector moment splits exactly into mass, inside-shift, and
outside-shift moments.  Uniform per-tuple remainders aggregate over at most
`H^k` tuples and `H` shifts.  These are finite identities and inequalities.
-/

open Finset Filter Real
open scoped BigOperators Topology
set_option maxHeartbeats 6000000
namespace GPY.CombinedMoments
open GPY.Detector GPY.DivisorExpansion GPY.MixedCombination GPY.CombinedRemainder
open GPY.MassRemainder GPY.Unweighted

noncomputable def combinedMass (X H R k : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc X (2 * X), combinedAggregateWeight R H k I degree c n

noncomputable def combinedInside (X H R k : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc X (2 * X), ∑ S ∈ (Finset.Icc 1 H).powersetCard k,
    (∑ h ∈ S, theta (n + h)) * (combinedTruncated R S I degree c n) ^ 2

noncomputable def combinedOutside (X H R k : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc X (2 * X), ∑ S ∈ (Finset.Icc 1 H).powersetCard k,
    (∑ h ∈ Finset.Icc 1 H \ S, theta (n + h)) * (combinedTruncated R S I degree c n) ^ 2

noncomputable def combinedLocalMass (X H R k : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ S ∈ (Finset.Icc 1 H).powersetCard k,
    unweightedMain X R S (combinedCoefficient R S I degree c)

noncomputable def combinedLocalInside (X H R k : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ S ∈ (Finset.Icc 1 H).powersetCard k, ∑ h ∈ S,
    generalPrimeLocal X R h S (combinedCoefficient R S I degree c)

noncomputable def combinedLocalOutside (X H R k : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ S ∈ (Finset.Icc 1 H).powersetCard k, ∑ h ∈ Finset.Icc 1 H \ S,
    generalPrimeLocal X R h S (combinedCoefficient R S I degree c)

/-- The first moment of the nonnegative combined weight has the usual GPY
three-component decomposition. -/
theorem combined_firstMoment_eq_components (X H R k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) :
    firstMoment X H (combinedAggregateWeight R H k I degree c) =
      combinedInside X H R k I degree c + combinedOutside X H R k I degree c -
        Real.log (3 * (X : ℝ)) * combinedMass X H R k I degree c := by
  classical
  have hsplit (n : ℕ) : windowTheta n H * combinedAggregateWeight R H k I degree c n =
      (∑ S ∈ (Finset.Icc 1 H).powersetCard k,
        (∑ h ∈ S, theta (n + h)) * (combinedTruncated R S I degree c n) ^ 2) +
      (∑ S ∈ (Finset.Icc 1 H).powersetCard k,
        (∑ h ∈ Finset.Icc 1 H \ S, theta (n + h)) * (combinedTruncated R S I degree c n) ^ 2) := by
    unfold windowTheta combinedAggregateWeight
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    have hsub := (Finset.mem_powersetCard.mp hS).1
    have hs := Finset.sum_sdiff (f := fun h => theta (n + h)) hsub
    rw [← add_mul]
    congr 1
    linarith
  unfold firstMoment combinedInside combinedOutside combinedMass
  simp_rw [sub_mul, hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem combinedMass_eq_sum_squares (X H R k : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ) :
    combinedMass X H R k I degree c =
      ∑ S ∈ (Finset.Icc 1 H).powersetCard k,
        ∑ n ∈ Finset.Ioc X (2 * X), (combinedTruncated R S I degree c n) ^ 2 := by
  classical
  unfold combinedMass combinedAggregateWeight
  rw [Finset.sum_comm]

theorem combinedInside_eq_sum_primeMoments (X H R k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) :
    combinedInside X H R k I degree c =
      ∑ S ∈ (Finset.Icc 1 H).powersetCard k, ∑ h ∈ S,
        generalPrimeMoment X R h S (combinedCoefficient R S I degree c) := by
  classical
  unfold combinedInside generalPrimeMoment combinedTruncated
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

theorem combinedOutside_eq_sum_primeMoments (X H R k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) :
    combinedOutside X H R k I degree c =
      ∑ S ∈ (Finset.Icc 1 H).powersetCard k, ∑ h ∈ Finset.Icc 1 H \ S,
        generalPrimeMoment X R h S (combinedCoefficient R S I degree c) := by
  classical
  unfold combinedOutside generalPrimeMoment combinedTruncated
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Per-tuple unweighted errors accumulate over at most `H^k` tuples. -/
theorem combined_mass_local_error_le (X H R k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (herr : ∀ S ∈ (Finset.Icc 1 H).powersetCard k,
      |(∑ n ∈ Finset.Ioc X (2 * X), (combinedTruncated R S I degree c n) ^ 2) -
        unweightedMain X R S (combinedCoefficient R S I degree c)| ≤ D) :
    |combinedMass X H R k I degree c - combinedLocalMass X H R k I degree c| ≤
      (H : ℝ) ^ k * D := by
  classical
  let P := (Finset.Icc 1 H).powersetCard k
  have hcard : (P.card : ℝ) ≤ (H : ℝ) ^ k := by exact_mod_cast card_window_subsets_le H k
  rw [combinedMass_eq_sum_squares, combinedLocalMass, ← Finset.sum_sub_distrib]
  change |∑ S ∈ P, ((∑ n ∈ Finset.Ioc X (2 * X), (combinedTruncated R S I degree c n) ^ 2) -
      unweightedMain X R S (combinedCoefficient R S I degree c))| ≤ (H : ℝ) ^ k * D
  calc
    _ ≤ ∑ S ∈ P, |(∑ n ∈ Finset.Ioc X (2 * X), (combinedTruncated R S I degree c n) ^ 2) -
        unweightedMain X R S (combinedCoefficient R S I degree c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ P, D := Finset.sum_le_sum herr
    _ = (P.card : ℝ) * D := by simp
    _ ≤ (H : ℝ) ^ k * D := mul_le_mul_of_nonneg_right hcard hD

/-- General aggregation lemma for uniform errors over tuples and a
subset of shifts. -/
theorem combined_sum_tuple_shift_errors_le (H k : ℕ) (T : Finset ℕ → Finset ℕ)
    (F G : Finset ℕ → ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hT : ∀ S ∈ (Finset.Icc 1 H).powersetCard k, T S ⊆ Finset.Icc 1 H)
    (herr : ∀ S ∈ (Finset.Icc 1 H).powersetCard k, ∀ h ∈ T S, |F S h - G S h| ≤ D) :
    |∑ S ∈ (Finset.Icc 1 H).powersetCard k, ∑ h ∈ T S, (F S h - G S h)| ≤
      (H : ℝ) ^ k * (H : ℝ) * D := by
  classical
  let P := (Finset.Icc 1 H).powersetCard k
  have hP : (P.card : ℝ) ≤ (H : ℝ) ^ k := by exact_mod_cast card_window_subsets_le H k
  have hcard (S : Finset ℕ) (hS : S ∈ P) : ((T S).card : ℝ) ≤ H := by
    have hc := Finset.card_le_card (hT S hS)
    have hc' : (T S).card ≤ H := by simpa [Nat.card_Icc] using hc
    exact_mod_cast hc'
  have hsum (S : Finset ℕ) (hS : S ∈ P) : (∑ h ∈ T S, |F S h - G S h|) ≤ (H : ℝ) * D := by
    calc
      _ ≤ ∑ _h ∈ T S, D := Finset.sum_le_sum (herr S hS)
      _ = ((T S).card : ℝ) * D := by simp
      _ ≤ (H : ℝ) * D := mul_le_mul_of_nonneg_right (hcard S hS) hD
  change |∑ S ∈ P, ∑ h ∈ T S, (F S h - G S h)| ≤ (H : ℝ) ^ k * H * D
  calc
    _ ≤ ∑ S ∈ P, |∑ h ∈ T S, (F S h - G S h)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ P, ∑ h ∈ T S, |F S h - G S h| := by
      exact Finset.sum_le_sum (fun S hS => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _S ∈ P, (H : ℝ) * D := Finset.sum_le_sum hsum
    _ = (P.card : ℝ) * ((H : ℝ) * D) := by simp
    _ ≤ (H : ℝ) ^ k * ((H : ℝ) * D) :=
      mul_le_mul_of_nonneg_right hP (mul_nonneg (Nat.cast_nonneg H) hD)
    _ = _ := by ring

/-- Uniform pointwise prime errors control the aggregate inside moment. -/
theorem combined_inside_local_error_le (X H R k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (herr : ∀ S ∈ (Finset.Icc 1 H).powersetCard k, ∀ h ∈ Finset.Icc 1 H,
      |generalPrimeMoment X R h S (combinedCoefficient R S I degree c) -
        generalPrimeLocal X R h S (combinedCoefficient R S I degree c)| ≤ D) :
    |combinedInside X H R k I degree c - combinedLocalInside X H R k I degree c| ≤
      (H : ℝ) ^ k * H * D := by
  classical
  rw [combinedInside_eq_sum_primeMoments, combinedLocalInside, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  apply combined_sum_tuple_shift_errors_le H k (fun S => S) _ _ D hD
  · intro S hS
    exact (Finset.mem_powersetCard.mp hS).1
  · intro S hS h hh
    exact herr S hS h ((Finset.mem_powersetCard.mp hS).1 hh)

/-- The analogous bound for the outside moment. -/
theorem combined_outside_local_error_le (X H R k : ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (herr : ∀ S ∈ (Finset.Icc 1 H).powersetCard k, ∀ h ∈ Finset.Icc 1 H,
      |generalPrimeMoment X R h S (combinedCoefficient R S I degree c) -
        generalPrimeLocal X R h S (combinedCoefficient R S I degree c)| ≤ D) :
    |combinedOutside X H R k I degree c - combinedLocalOutside X H R k I degree c| ≤
      (H : ℝ) ^ k * H * D := by
  classical
  rw [combinedOutside_eq_sum_primeMoments, combinedLocalOutside, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  apply combined_sum_tuple_shift_errors_le H k (fun S => Finset.Icc 1 H \ S) _ _ D hD
  · intro S hS
    exact Finset.sdiff_subset
  · intro S hS h hh
    exact herr S hS h (Finset.sdiff_subset hh)

#print axioms combined_firstMoment_eq_components
#print axioms combinedMass_eq_sum_squares
#print axioms combinedInside_eq_sum_primeMoments
#print axioms combinedOutside_eq_sum_primeMoments
#print axioms combined_mass_local_error_le
#print axioms combined_sum_tuple_shift_errors_le
#print axioms combined_inside_local_error_le
#print axioms combined_outside_local_error_le
end GPY.CombinedMoments
