import Submission.Erdos68FixedPointCalc

/-!
# Soundness of a finite fixed-point ceiling certificate

All certificates in this file are finite statements.  If the rational
value `q` equalled the factorial-minus-one series, failure of divisibility
of the ceiling at index `n` excludes `q.den` from dividing `(n-1)!`.
Nothing here asserts infinitely many such failures or irrationality.
-/

namespace Erdos68FixedPoint

open Erdos68Window Erdos68Carry

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

/-- The unmodded fixed-point floor sum, indexed from factorial `2!`. -/
def roundedSum (W len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, W / ((i + 2).factorial - 1)

lemma gridScale_pos : 0 < gridScale := by
  norm_num [gridScale]

/-- Loop invariant: its factorial is exact and its accumulator is exactly
    the residue of the finite rounded sum. -/
theorem roundedLoop_correct (W M k : ℕ) :
    (roundedLoop W M k).1 = (k + 2).factorial ∧
    (roundedLoop W M k).2 = roundedSum W (k + 1) % M := by
  induction k with
  | zero =>
    simp [roundedLoop, roundedSum, Nat.factorial]
  | succ k ih =>
    obtain ⟨hf, hz⟩ := ih
    cases hstate : roundedLoop W M k with
    | mk f z =>
      have hf' : f = (k + 2).factorial := by simpa [hstate] using hf
      have hz' : z = roundedSum W (k + 1) % M := by simpa [hstate] using hz
      simp only [roundedLoop, hstate]
      constructor
      · rw [hf']
        simpa only [Nat.add_assoc, Nat.reduceAdd] using
          (Nat.factorial_succ (k + 2)).symm
      · rw [hf', hz']
        have hsum : roundedSum W (k + 1 + 1) =
            roundedSum W (k + 1) + W / ((k + 3).factorial - 1) := by
          unfold roundedSum
          rw [Finset.sum_range_succ]
        rw [hsum]
        have hfac : (k + 3).factorial = (k + 3) * (k + 2).factorial := by
          simpa only [Nat.add_assoc, Nat.reduceAdd] using Nat.factorial_succ (k + 2)
        rw [hfac]
        simp [Nat.add_mod]

/-- `roundedResidue` really is the desired residue of the floor sum. -/
theorem roundedResidue_correct (n : ℕ) (hn : 2 ≤ n) :
    roundedResidue n =
      roundedSum (gridScale * n.factorial) (n - 1) % (gridScale * n) := by
  have hi := (roundedLoop_correct (gridScale * n.factorial) (gridScale * n) (n - 2)).2
  have hlen : n - 2 + 1 = n - 1 := by omega
  simpa only [roundedResidue, hlen] using hi

/-- Denominators of the factorial-minus-one summands are positive. -/
lemma summand_den_pos (i : ℕ) : 0 < (i + 2).factorial - 1 := by
  have hf : 2 ≤ (i + 2).factorial := by
    simpa using Nat.factorial_le (show 2 ≤ i + 2 by omega)
  omega

/-- Rounding a summand down loses at most one unit of the fixed-point grid. -/
lemma roundedTerm_bounds (K F i : ℕ) (hK : 0 < K) :
    ((K * F / ((i + 2).factorial - 1) : ℕ) : ℚ) / (K : ℚ) ≤
        (F : ℚ) / (((i + 2).factorial - 1 : ℕ) : ℚ) ∧
    (F : ℚ) / (((i + 2).factorial - 1 : ℕ) : ℚ) ≤
        ((K * F / ((i + 2).factorial - 1) + 1 : ℕ) : ℚ) / (K : ℚ) := by
  let d : ℕ := (i + 2).factorial - 1
  have hd : 0 < d := summand_den_pos i
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hKQ : (0 : ℚ) < K := by exact_mod_cast hK
  have hlo : K * F / d * d ≤ K * F := Nat.div_mul_le_self _ _
  have hhi : K * F < (K * F / d + 1) * d :=
    (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self _)
  have hloQ : ((K * F / d : ℕ) : ℚ) * (d : ℚ) ≤ (K : ℚ) * (F : ℚ) := by
    exact_mod_cast hlo
  have hhiQ : (K : ℚ) * (F : ℚ) ≤ ((K * F / d + 1 : ℕ) : ℚ) * (d : ℚ) := by
    exact_mod_cast hhi.le
  change ((K * F / d : ℕ) : ℚ) / (K : ℚ) ≤ (F : ℚ) / (d : ℚ) ∧
    (F : ℚ) / (d : ℚ) ≤ ((K * F / d + 1 : ℕ) : ℚ) / (K : ℚ)
  constructor
  · apply (div_le_div_iff₀ hKQ hdQ).2
    simpa only [mul_comm] using hloQ
  · apply (div_le_div_iff₀ hdQ hKQ).2
    simpa only [mul_comm] using hhiQ

/-- The exact rational factorial-scaled partial sum as a range sum. -/
lemma scaledPartial_eq_range (n : ℕ) :
    scaledPartial n = ∑ i ∈ Finset.range (n - 1),
      (n.factorial : ℚ) / (((i + 2).factorial - 1 : ℕ) : ℚ) := by
  unfold scaledPartial A
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  have hlen : n + 1 - 2 = n - 1 := by omega
  rw [hlen, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hf : 1 ≤ (i + 2).factorial := Nat.factorial_pos _
  rw [Nat.cast_sub hf]
  simp [Nat.add_comm, div_eq_mul_inv]

/-- The total rounding error is at most the number of summands divided by
    the grid scale; no rational partial sum is evaluated by the kernel. -/
theorem roundedSum_bounds (n K : ℕ) (hK : 0 < K) :
    (roundedSum (K * n.factorial) (n - 1) : ℚ) / (K : ℚ) ≤ scaledPartial n ∧
    scaledPartial n ≤
      ((roundedSum (K * n.factorial) (n - 1) + (n - 1) : ℕ) : ℚ) / (K : ℚ) := by
  have hl := Finset.sum_le_sum (s := Finset.range (n - 1))
    (fun i _ => (roundedTerm_bounds K n.factorial i hK).1)
  have hu := Finset.sum_le_sum (s := Finset.range (n - 1))
    (fun i _ => (roundedTerm_bounds K n.factorial i hK).2)
  rw [scaledPartial_eq_range]
  constructor
  · simpa only [roundedSum, Nat.cast_sum, Finset.sum_div] using hl
  · simpa [roundedSum, ← Finset.sum_div, ← Nat.cast_sum,
      Finset.sum_add_distrib, Finset.card_range] using hu

/-- Soundness of the finite certificate: it gives both the exact ceiling
    residue and its nondivisibility by the index. -/
theorem certificate_ceiling_data (n : ℕ) (hn : 2 ≤ n) (hc : HasCertificate n) :
    C n % (n : ℤ) = (((roundedResidue n / gridScale + 1) % n : ℕ) : ℤ) ∧
      ¬ ((n : ℤ) ∣ C n) := by
  let K : ℕ := gridScale
  let Z : ℕ := roundedSum (K * n.factorial) (n - 1)
  have hK : 0 < K := gridScale_pos
  have hKQ : (0 : ℚ) < K := by exact_mod_cast hK
  have hr : roundedResidue n = Z % (K * n) := roundedResidue_correct n hn
  rcases hc with ⟨hpositive, hsmall, hnot⟩
  change 0 < roundedResidue n % K at hpositive
  change roundedResidue n % K + n < K at hsmall
  change (roundedResidue n / K + 1) % n ≠ 0 at hnot
  have hmod : Z % (K * n) % K = Z % K :=
    Nat.mod_mod_of_dvd Z (dvd_mul_right K n)
  have hpositive' : 0 < Z % K := by
    simpa only [hr, hmod] using hpositive
  have hsmall' : Z % K + n < K := by
    simpa only [hr, hmod] using hsmall
  have hnot' : (Z / K + 1) % n ≠ 0 := by
    simpa only [hr, Nat.mod_mul_right_div_self, Nat.mod_add_mod] using hnot
  have hZ : (Z : ℚ) = (K : ℚ) * ((Z / K : ℕ) : ℚ) + ((Z % K : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod Z K).symm
  have hpQ : (0 : ℚ) < ((Z % K : ℕ) : ℚ) := by exact_mod_cast hpositive'
  have hsQ : ((Z % K : ℕ) : ℚ) + (n : ℚ) < (K : ℚ) := by exact_mod_cast hsmall'
  have hsubQ : ((n - 1 : ℕ) : ℚ) ≤ (n : ℚ) := by
    exact_mod_cast Nat.sub_le n 1
  have hb := roundedSum_bounds n K hK
  change (Z : ℚ) / (K : ℚ) ≤ scaledPartial n ∧
    scaledPartial n ≤ ((Z + (n - 1) : ℕ) : ℚ) / (K : ℚ) at hb
  have hlower : ((Z / K : ℕ) : ℚ) < scaledPartial n := by
    have h : ((Z / K : ℕ) : ℚ) < (Z : ℚ) / (K : ℚ) := by
      apply (lt_div_iff₀ hKQ).2
      nlinarith [hZ]
    exact h.trans_le hb.1
  have hupper : scaledPartial n < ((Z / K : ℕ) : ℚ) + 1 := by
    have h : ((Z + (n - 1) : ℕ) : ℚ) / (K : ℚ) <
        ((Z / K : ℕ) : ℚ) + 1 := by
      apply (div_lt_iff₀ hKQ).2
      push_cast
      nlinarith [hZ]
    exact hb.2.trans_lt h
  have hceil : C n = ((Z / K : ℕ) : ℤ) + 1 := by
    unfold C
    apply Int.ceil_eq_iff.mpr
    have hcast : ((((Z / K : ℕ) : ℤ) + 1 : ℤ) : ℚ) =
        ((Z / K : ℕ) : ℚ) + 1 := by
      push_cast
      rfl
    rw [hcast]
    constructor
    · simpa only [add_sub_cancel_right] using hlower
    · exact hupper.le
  have hquot : (roundedResidue n / K + 1) % n = (Z / K + 1) % n := by
    rw [hr, Nat.mod_mul_right_div_self, Nat.mod_add_mod]
  constructor
  · change C n % (n : ℤ) = (((roundedResidue n / K + 1) % n : ℕ) : ℤ)
    rw [hceil, hquot]
    norm_cast
  · intro hd
    rw [hceil] at hd
    have hd' : n ∣ Z / K + 1 := by
      apply Int.ofNat_dvd.mp
      simpa using hd
    exact hnot' (Nat.mod_eq_zero_of_dvd hd')

/-- The certificate's computed number is exactly the ceiling's residue. -/
theorem certificate_C_mod (n : ℕ) (hn : 2 ≤ n) (hc : HasCertificate n) :
    C n % (n : ℤ) = (((roundedResidue n / gridScale + 1) % n : ℕ) : ℤ) :=
  (certificate_ceiling_data n hn hc).1

/-- The exact ceiling is not divisible by the certified index. -/
theorem certificate_not_dvd (n : ℕ) (hn : 2 ≤ n) (hc : HasCertificate n) :
    ¬ ((n : ℤ) ∣ C n) :=
  (certificate_ceiling_data n hn hc).2

/-- A factorial multiple of a rational is integral whenever its reduced
    denominator divides that factorial (no size bound is required). -/
lemma factorial_mul_rat_integer_of_dvd (q : ℚ) (m : ℕ)
    (hden : q.den ∣ m.factorial) :
    ∃ z : ℤ, (m.factorial : ℝ) * (q : ℝ) = (z : ℝ) := by
  obtain ⟨t, ht⟩ := hden
  have hq : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num q
  refine ⟨q.num * (t : ℤ), ?_⟩
  calc
    (m.factorial : ℝ) * (q : ℝ) = ((q : ℝ) * (q.den : ℝ)) * (t : ℝ) := by
      rw [ht, Nat.cast_mul]
      ring
    _ = (q.num : ℝ) * (t : ℝ) := by rw [hq]
    _ = ((q.num * (t : ℤ) : ℤ) : ℝ) := by push_cast; rfl

/-- If a rational value has denominator dividing `m!`, the next ceiling
    is divisible by `m+1`. -/
theorem rational_implies_next_C_dvd (q : ℚ) (hq : series = (q : ℝ))
    (m : ℕ) (hm : 3 ≤ m) (hden : q.den ∣ m.factorial) :
    ((m + 1 : ℕ) : ℤ) ∣ C (m + 1) := by
  obtain ⟨z, hz⟩ := factorial_mul_rat_integer_of_dvd q m hden
  rw [← hq] at hz
  have hnext : (((m + 1).factorial : ℕ) : ℝ) * series =
      (((((m + 1 : ℕ) : ℤ) * z : ℤ)) : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    rw [mul_assoc, hz]
  have hc := C_eq_scaled_series_of_integer (m + 1) (by omega)
    (((m + 1 : ℕ) : ℤ) * z) hnext
  have hc' : (C (m + 1) : ℝ) =
      (((((m + 1 : ℕ) : ℤ) * z : ℤ)) : ℝ) := hc.trans hnext
  refine ⟨z, ?_⟩
  exact_mod_cast hc'

/-- A single successful certificate rules out all rational values whose
    reduced denominator divides the preceding factorial. -/
theorem certificate_excludes_factorial_denominators (n : ℕ) (hn : 4 ≤ n)
    (hc : HasCertificate n) (q : ℚ) (hq : series = (q : ℝ)) :
    ¬ q.den ∣ (n - 1).factorial := by
  intro hd
  have hdiv := rational_implies_next_C_dvd q hq (n - 1) (by omega) hd
  have hindex : n - 1 + 1 = n := by omega
  apply certificate_not_dvd n (by omega) hc
  simpa only [hindex] using hdiv

/-- A kernel-checked failure of ceiling divisibility at index 5000. -/
theorem C_5000_not_dvd : ¬ ((5000 : ℤ) ∣ C 5000) :=
  certificate_not_dvd 5000 (by norm_num) certificate_5000

/-- No rational value of the series has reduced denominator dividing 4999!. -/
theorem denominator_not_dvd_factorial_4999 (q : ℚ) (hq : series = (q : ℝ)) :
    ¬ q.den ∣ (4999 : ℕ).factorial := by
  simpa using certificate_excludes_factorial_denominators 5000 (by norm_num)
    certificate_5000 q hq

/-- The excluded family is not confined to the earlier `10^80` bound. -/
theorem factorial_4999_gt_pow80 : 10 ^ 80 < (4999 : ℕ).factorial := by
  have h100 : (10 : ℕ) ^ 80 < (100 : ℕ).factorial := by
    norm_num [Nat.factorial]
  exact h100.trans_le (Nat.factorial_le (by norm_num : 100 ≤ 4999))

/-- In particular even the specific denominator `4999!`, well above
    `10^80`, is excluded. -/
theorem denominator_ne_factorial_4999 (q : ℚ) (hq : series = (q : ℝ)) :
    q.den ≠ (4999 : ℕ).factorial := by
  intro heq
  apply denominator_not_dvd_factorial_4999 q hq
  rw [heq]

#print axioms certificate_not_dvd
#print axioms rational_implies_next_C_dvd
#print axioms certificate_excludes_factorial_denominators
#print axioms C_5000_not_dvd
#print axioms denominator_not_dvd_factorial_4999
#print axioms denominator_ne_factorial_4999

end Erdos68FixedPoint
