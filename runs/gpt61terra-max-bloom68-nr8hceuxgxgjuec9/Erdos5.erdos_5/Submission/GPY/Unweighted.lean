import Submission.GPY.ResidueCounts
import Submission.GPY.ErrorHarmonic

/-!
# The unweighted GPY square: elementary remainder

The unweighted moment has no prime-distribution input.  We expand the
square into divisor pairs, count tuple roots modulo their lcm, and bound the
sum of the resulting absolute errors using squarefree multiplicity and a
harmonic divisor estimate.  The explicit lcm sum left in the main term still
requires the analytic GPY local-main-term asymptotic.
-/

open Finset
open scoped BigOperators ArithmeticFunction.omega

namespace GPY.Unweighted

open GPY.DivisorExpansion GPY.ResidueCounts GPY.Progressions
open GPY.ErrorMultiplicity GPY.ErrorHarmonic GPY.DivisorHarmonic

/-- The all-root analogue of the prime-progression lcm weight. -/
noncomputable def rootWeight (R : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
    if Nat.lcm d e = q then |w d * w e| * ((roots q S).card : ℝ) else 0

theorem rootWeight_nonneg (R : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (q : ℕ) :
    0 ≤ rootWeight R S w q := by
  classical
  unfold rootWeight
  apply Finset.sum_nonneg
  intro d hd
  apply Finset.sum_nonneg
  intro e he
  split_ifs <;> positivity

/-- If the coefficients vanish off squarefree integers, so does the
all-root lcm weight. -/
theorem rootWeight_eq_zero_of_not_squarefree (R q : ℕ) (S : Finset ℕ)
    (w : ℕ → ℝ) (hsupp : ∀ d, ¬ Squarefree d → w d = 0)
    (hq : ¬ Squarefree q) : rootWeight R S w q = 0 := by
  classical
  unfold rootWeight
  apply Finset.sum_eq_zero
  intro d hd
  apply Finset.sum_eq_zero
  intro e he
  split_ifs with hde
  · by_cases hds : Squarefree d
    · have hes : ¬ Squarefree e := by
        intro hes
        apply hq
        simpa only [hde] using squarefree_lcm hds hes
      simp [hsupp e hes]
    · simp [hsupp d hds]
  · rfl

/-- The squarefree root count and lcm-pair count give the usual
`(3|S|)^ω(q)` all-root multiplicity. -/
theorem rootWeight_squarefree_le (R q : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hw : ∀ d ∈ Finset.Icc 1 R, |w d| ≤ B)
    (hq : Squarefree q) :
    rootWeight R S w q ≤ B ^ 2 * (((3 * S.card) ^ ω q : ℕ) : ℝ) := by
  classical
  have hsum : rootWeight R S w q ≤
      ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        if Nat.lcm d e = q then B ^ 2 * ((roots q S).card : ℝ) else 0 := by
    unfold rootWeight
    apply Finset.sum_le_sum
    intro d hd
    apply Finset.sum_le_sum
    intro e he
    split_ifs with hde
    · have hm : |w d * w e| ≤ B ^ 2 := by
        rw [abs_mul, pow_two]
        exact mul_le_mul (hw d hd) (hw e he) (abs_nonneg _) hB
      exact mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)
    · exact le_rfl
  have hcount :
      (∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        if Nat.lcm d e = q then B ^ 2 * ((roots q S).card : ℝ) else 0) =
        ((lcmPairs R q).card : ℝ) * (B ^ 2 * ((roots q S).card : ℝ)) := by
    calc
      _ = ∑ de ∈ ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)),
          if Nat.lcm de.1 de.2 = q then B ^ 2 * ((roots q S).card : ℝ) else 0 := by
        rw [Finset.sum_product]
      _ = ∑ _de ∈ lcmPairs R q, B ^ 2 * ((roots q S).card : ℝ) := by
        rw [lcmPairs, Finset.sum_filter]
      _ = _ := by simp
  have hc : ((lcmPairs R q).card : ℝ) ≤ (3 : ℝ) ^ ω q := by
    exact_mod_cast card_lcmPairs_le R q hq
  have hr : ((roots q S).card : ℝ) ≤ (S.card : ℝ) ^ ω q := by
    exact_mod_cast GPY.RootBounds.card_roots_squarefree_le q hq S
  have hcr : ((lcmPairs R q).card : ℝ) * ((roots q S).card : ℝ) ≤
      (3 : ℝ) ^ ω q * (S.card : ℝ) ^ ω q :=
    mul_le_mul hc hr (Nat.cast_nonneg _) (by positivity)
  calc
    _ ≤ _ := hsum
    _ = B ^ 2 * (((lcmPairs R q).card : ℝ) * ((roots q S).card : ℝ)) := by
      rw [hcount]
      ring
    _ ≤ B ^ 2 * ((3 : ℝ) ^ ω q * (S.card : ℝ) ^ ω q) :=
      mul_le_mul_of_nonneg_left hcr (sq_nonneg B)
    _ = _ := by simp [Nat.cast_pow, Nat.cast_mul, mul_pow]

/-- Harmonic sum of the all-root multiplicity. -/
theorem rootWeight_harmonic_le (R Y : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hw : ∀ d ∈ Finset.Icc 1 R, |w d| ≤ B)
    (hsupp : ∀ d, ¬ Squarefree d → w d = 0) :
    (∑ q ∈ Finset.Icc 1 Y, rootWeight R S w q / (q : ℝ)) ≤
      B ^ 2 * (1 + Real.log (Y : ℝ)) ^ (3 * S.card) := by
  classical
  let Q := Finset.Icc 1 Y
  let Qsf := Q.filter Squarefree
  have hfilter : (∑ q ∈ Qsf, rootWeight R S w q / (q : ℝ)) =
      ∑ q ∈ Q, rootWeight R S w q / (q : ℝ) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    have hn : ¬ Squarefree q := by
      intro hsq
      exact hnot (Finset.mem_filter.mpr ⟨hq, hsq⟩)
    rw [rootWeight_eq_zero_of_not_squarefree R q S w hsupp hn]
    simp
  rw [← hfilter]
  calc
    _ ≤ ∑ q ∈ Qsf, B ^ 2 * (((3 * S.card) ^ ω q : ℕ) : ℝ) / (q : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
      exact rootWeight_squarefree_le R q S w B hB hw (Finset.mem_filter.mp hq).2
    _ = B ^ 2 * ∑ q ∈ Qsf, (((3 * S.card) ^ ω q : ℕ) : ℝ) / (q : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      ring
    _ ≤ B ^ 2 * (1 + Real.log (Y : ℝ)) ^ (3 * S.card) :=
      mul_le_mul_of_nonneg_left (sum_squarefree_factorWeight_le_log (3 * S.card) Y)
        (sq_nonneg B)

/-- Removing the harmonic denominator costs at most `Y`. -/
theorem sum_rootWeight_le (R Y : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hw : ∀ d ∈ Finset.Icc 1 R, |w d| ≤ B)
    (hsupp : ∀ d, ¬ Squarefree d → w d = 0) :
    (∑ q ∈ Finset.Icc 1 Y, rootWeight R S w q) ≤
      B ^ 2 * (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ (3 * S.card) := by
  classical
  have hterm : ∀ q ∈ Finset.Icc 1 Y,
      rootWeight R S w q ≤ (Y : ℝ) * (rootWeight R S w q / (q : ℝ)) := by
    intro q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hqY : (q : ℝ) ≤ Y := by exact_mod_cast (Finset.mem_Icc.mp hq).2
    have hn := rootWeight_nonneg R S w q
    have hdiv : 0 ≤ rootWeight R S w q / (q : ℝ) := div_nonneg hn hq0.le
    calc
      _ = (q : ℝ) * (rootWeight R S w q / (q : ℝ)) := by field_simp
      _ ≤ (Y : ℝ) * (rootWeight R S w q / (q : ℝ)) :=
        mul_le_mul_of_nonneg_right hqY hdiv
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Y, (Y : ℝ) * (rootWeight R S w q / (q : ℝ)) :=
      Finset.sum_le_sum hterm
    _ = (Y : ℝ) * ∑ q ∈ Finset.Icc 1 Y, rootWeight R S w q / (q : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ (Y : ℝ) * (B ^ 2 * (1 + Real.log (Y : ℝ)) ^ (3 * S.card)) :=
      mul_le_mul_of_nonneg_left (rootWeight_harmonic_le R Y S w B hB hw hsupp)
        (Nat.cast_nonneg Y)
    _ = _ := by ring

/-- Exact local main term for the unweighted squared divisor sum. -/
noncomputable def unweightedMain (X R : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
    (w d * w e) * (((roots (Nat.lcm d e) S).card : ℝ) *
      ((X : ℝ) / (Nat.lcm d e : ℝ)))

/-- Regroup the absolute root multiplicity by the lcm. -/
theorem group_rootWeight (R : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
      |w d * w e| * ((roots (Nat.lcm d e) S).card : ℝ)) =
      ∑ q ∈ Finset.Icc 1 (R ^ 2), rootWeight R S w q := by
  classical
  symm
  calc
    _ = ∑ q ∈ Finset.Icc 1 (R ^ 2), ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        if Nat.lcm d e = q then |w d * w e| * ((roots q S).card : ℝ) else 0 := by
      rfl
    _ = ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R, ∑ q ∈ Finset.Icc 1 (R ^ 2),
        if Nat.lcm d e = q then |w d * w e| * ((roots q S).card : ℝ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      have hq := lcm_in_range (X := R ^ 2) le_rfl hd he
      have hmem : Nat.lcm d e ∈ Finset.Icc 1 (R ^ 2) :=
        Finset.mem_Icc.mpr ⟨hq.1, hq.2⟩
      rw [Finset.sum_ite_eq]
      simp [hmem]

/-- Finite unweighted moment error, before the multiplicity estimate. -/
theorem unweighted_error_grouped (X R : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    |(∑ n ∈ Finset.Ioc X (2 * X),
        (divisorWeight (Finset.Icc 1 R) w S n) ^ 2) -
      unweightedMain X R S w| ≤
      2 * ∑ q ∈ Finset.Icc 1 (R ^ 2), rootWeight R S w q := by
  classical
  have hexp : (∑ n ∈ Finset.Ioc X (2 * X),
        (divisorWeight (Finset.Icc 1 R) w S n) ^ 2) =
      ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        (w d * w e) * ∑ n ∈ Finset.Ioc X (2 * X),
          if Nat.lcm d e ∣ Detector.tupleProduct S n then (1 : ℝ) else 0 := by
    simpa using weighted_square_expansion (Finset.Ioc X (2 * X))
      (Finset.Icc 1 R) w S (fun _ => 1)
  rw [hexp, unweightedMain, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 R, |(∑ e ∈ Finset.Icc 1 R,
          (w d * w e) * ∑ n ∈ Finset.Ioc X (2 * X),
            if Nat.lcm d e ∣ Detector.tupleProduct S n then (1 : ℝ) else 0) -
        (∑ e ∈ Finset.Icc 1 R,
          (w d * w e) * (((roots (Nat.lcm d e) S).card : ℝ) *
            ((X : ℝ) / (Nat.lcm d e : ℝ))))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        |(w d * w e) * ((∑ n ∈ Finset.Ioc X (2 * X),
            if Nat.lcm d e ∣ Detector.tupleProduct S n then (1 : ℝ) else 0) -
          (((roots (Nat.lcm d e) S).card : ℝ) * ((X : ℝ) / (Nat.lcm d e : ℝ))))| := by
      apply Finset.sum_le_sum
      intro d hd
      rw [← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        |w d * w e| * (2 * ((roots (Nat.lcm d e) S).card : ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro e he
      have hq := (lcm_in_range (X := R ^ 2) le_rfl hd he).1
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (dyadic_tuple_root_error X _ hq S) (abs_nonneg _)
    _ = _ := by
      rw [← group_rootWeight]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      ring

/-- An explicit unconditional GPY unweighted remainder.  The lcm sum in
`unweightedMain` has not yet been evaluated asymptotically. -/
theorem gpy_unweighted_error_le (X R ell : ℕ) (S : Finset ℕ) :
    |(∑ n ∈ Finset.Ioc X (2 * X), (Detector.truncated R ell S n) ^ 2) -
      unweightedMain X R S (gpyCoefficient R ell S)| ≤
      2 * (Real.log (R : ℝ) ^ (S.card + ell)) ^ 2 * (R ^ 2 : ℕ) *
        (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (3 * S.card) := by
  have hb := sum_rootWeight_le R (R ^ 2) S (gpyCoefficient R ell S)
    (Real.log (R : ℝ) ^ (S.card + ell))
    (pow_nonneg (Real.log_natCast_nonneg R) _)
    (fun d hd => abs_gpyCoefficient_le R ell S d hd)
    (gpyCoefficient_squarefree_support R ell S)
  have hm := unweighted_error_grouped X R S (gpyCoefficient R ell S)
  calc
    _ ≤ 2 * ∑ q ∈ Finset.Icc 1 (R ^ 2), rootWeight R S (gpyCoefficient R ell S) q := by
      simpa only [truncated_eq_divisorWeight] using hm
    _ ≤ 2 * ((Real.log (R : ℝ) ^ (S.card + ell)) ^ 2 * (R ^ 2 : ℕ) *
        (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (3 * S.card)) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

#print axioms rootWeight_squarefree_le
#print axioms rootWeight_harmonic_le
#print axioms sum_rootWeight_le
#print axioms group_rootWeight
#print axioms unweighted_error_grouped
#print axioms gpy_unweighted_error_le

end GPY.Unweighted
