import Submission.DivisorGrowth
import Mathlib.NumberTheory.FLT.Three

/-!
# Representations of perfect cubes

Fermat's last theorem for exponent three forces every representation of a
positive cube as a sum of two cubes to use a zero summand.  The divisor count,
however, can grow faster than any fixed power of the logarithm even on these
inputs.  These statements do not decide the unrestricted Erdős 829 problem.
-/

open AdditiveCombinatorics Asymptotics Filter

namespace Erdos829

/-- A sum of two natural cubes can be a cube only if one summand vanishes. -/
theorem cube_roots_zero_or (a b t : ℕ) (h : a ^ 3 + b ^ 3 = t ^ 3) :
    a = 0 ∨ b = 0 := by
  by_contra hn
  have ha : a ≠ 0 := fun h0 => hn (Or.inl h0)
  have hb : b ≠ 0 := fun h0 => hn (Or.inr h0)
  have ht : t ≠ 0 := by
    intro h0
    have ha3 : 0 < a ^ 3 := pow_pos (Nat.pos_of_ne_zero ha) 3
    subst t
    norm_num at h
    omega
  exact fermatLastTheoremThree a b t ha hb ht h

/-- The two ordered representations of a positive perfect cube are the boundary pairs. -/
theorem sumRep_positive_perfect_cube (t : ℕ) (ht : t ≠ 0) :
    sumRep cubes (t ^ 3) = 2 := by
  classical
  rw [sumRep_def]
  have hfilter : ((Finset.HasAntidiagonal.antidiagonal (t ^ 3)).filter
      (fun p : ℕ × ℕ => p.1 ∈ cubes ∧ p.2 ∈ cubes)) =
      {((0 : ℕ), t ^ 3), (t ^ 3, (0 : ℕ))} := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩ := Finset.mem_filter.mp hp
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hab : a ^ 3 + b ^ 3 = t ^ 3 := by rw [ha, hb]; exact hsum
      rcases cube_roots_zero_or a b t hab with hzero | hzero
      · have hp1 : p.1 = 0 := by rw [← ha, hzero]; simp
        have hp2 : p.2 = t ^ 3 := by omega
        have hp' : p = (0, t ^ 3) := Prod.ext hp1 hp2
        subst p
        simp
      · have hp2 : p.2 = 0 := by rw [← hb, hzero]; simp
        have hp1 : p.1 = t ^ 3 := by omega
        have hp' : p = (t ^ 3, 0) := Prod.ext hp1 hp2
        subst p
        simp
    · intro hp
      have h0 : (0 : ℕ) ∈ cubes := ⟨0, by norm_num⟩
      have ht3 : t ^ 3 ∈ cubes := ⟨t, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp), h0, ht3⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp), ht3, h0⟩
  rw [hfilter]
  have ht3 : t ^ 3 ≠ 0 := pow_ne_zero _ ht
  have hne : ((0 : ℕ), t ^ 3) ∉ ({(t ^ 3, (0 : ℕ))} : Finset (ℕ × ℕ)) := by
    intro heq
    have heq' := Finset.mem_singleton.mp heq
    have hfirst := congrArg Prod.fst heq'
    exact ht3 hfirst.symm
  rw [Finset.card_insert_of_notMem hne, Finset.card_singleton]

/-- At zero, the two boundary pairs coincide. -/
theorem sumRep_cubes_zero : sumRep cubes 0 = 1 := by
  classical
  have h0 : (0 : ℕ) ∈ cubes := ⟨0, by norm_num⟩
  rw [sumRep_def]
  simp [Finset.filter_singleton, h0]

/-- Exact ordered representation count for every perfect-cube input. -/
theorem sumRep_perfect_cube (t : ℕ) :
    sumRep cubes (t ^ 3) = if t = 0 then 1 else 2 := by
  by_cases ht : t = 0
  · subst t
    simpa using sumRep_cubes_zero
  · simpa [ht] using sumRep_positive_perfect_cube t ht

/-- Every divisor of `t` is also a divisor of `t³`, including the convention at zero. -/
theorem divisors_card_le_cube (t : ℕ) :
    t.divisors.card ≤ (t ^ 3).divisors.card := by
  by_cases ht : t = 0
  · subst t
    simp
  · apply Finset.card_le_card
    exact Nat.divisors_subset_of_dvd (pow_ne_zero 3 ht) (dvd_pow_self t (by decide))

/-- On natural inputs the logarithm of a cube is three times the logarithm. -/
theorem log_nat_cube (t : ℕ) :
    Real.log ((t ^ 3 : ℕ) : ℝ) = 3 * Real.log t := by
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]

/-- Even along perfect-cube inputs, the divisor count is not bounded by any
fixed power of the logarithm of the input. -/
theorem divisor_count_cubes_not_polylog :
    ¬ ∃ C : ℕ, (fun t : ℕ => ((t ^ 3).divisors.card : ℝ)) =O[atTop]
      (fun t : ℕ => Real.log ((t ^ 3 : ℕ) : ℝ) ^ C) := by
  rintro ⟨C, h⟩
  apply divisor_count_not_polylog
  refine ⟨C, ?_⟩
  have hdiv : (fun t : ℕ => (t.divisors.card : ℝ)) =O[atTop]
      (fun t : ℕ => ((t ^ 3).divisors.card : ℝ)) := by
    apply IsBigO.of_norm_le
    intro t
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast divisors_card_le_cube t
  have hlog : (fun t : ℕ => Real.log ((t ^ 3 : ℕ) : ℝ) ^ C) =O[atTop]
      (fun t : ℕ => Real.log t ^ C) := by
    simpa only [log_nat_cube, mul_pow] using
      (isBigO_const_mul_self ((3 : ℝ) ^ C) (fun t : ℕ => Real.log t ^ C) atTop)
  exact hdiv.trans (h.trans hlog)

/-- For every logarithmic power, constant, and threshold, there is a larger
positive cube whose divisor count beats that bound but whose representation
count is exactly two. -/
theorem exists_large_divisor_count_perfect_cube (C : ℕ) (K : ℝ) (M : ℕ) :
    ∃ t : ℕ, M < t ∧ M < t ^ 3 ∧ t ≠ 0 ∧
      K * Real.log ((t ^ 3 : ℕ) : ℝ) ^ C < ((t ^ 3).divisors.card : ℝ) ∧
      sumRep cubes (t ^ 3) = 2 := by
  classical
  have hnot : ¬ ((fun t : ℕ => ((t ^ 3).divisors.card : ℝ)) =O[atTop]
      (fun t : ℕ => Real.log ((t ^ 3 : ℕ) : ℝ) ^ C)) :=
    fun h => divisor_count_cubes_not_polylog ⟨C, h⟩
  have hex : ∃ t : ℕ, max (M + 1) 1 ≤ t ∧
      K * Real.log ((t ^ 3 : ℕ) : ℝ) ^ C < ((t ^ 3).divisors.card : ℝ) := by
    by_contra h
    apply hnot
    apply IsBigO.of_bound K
    filter_upwards [eventually_ge_atTop (max (M + 1) 1)] with t ht
    have hnlt : ¬ K * Real.log ((t ^ 3 : ℕ) : ℝ) ^ C <
        ((t ^ 3).divisors.card : ℝ) := fun hg => h ⟨t, ht, hg⟩
    have hlog : 0 ≤ Real.log ((t ^ 3 : ℕ) : ℝ) ^ C :=
      pow_nonneg (Real.log_natCast_nonneg _) _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog]
    exact le_of_not_gt hnlt
  obtain ⟨t, ht, hgrow⟩ := hex
  have hM : M < t := by
    have := (le_max_left (M + 1) 1).trans ht
    omega
  have ht1 : 1 ≤ t := (le_max_right (M + 1) 1).trans ht
  have ht0 : t ≠ 0 := Nat.ne_of_gt (by omega)
  have hcube : t ≤ t ^ 3 := le_self_pow₀ ht1 (by decide)
  exact ⟨t, hM, hM.trans_le hcube, ht0, hgrow, sumRep_positive_perfect_cube t ht0⟩

end Erdos829
