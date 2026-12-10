import Submission.Common

open scoped BigOperators

namespace Erdos126Proof

/-! ## The logarithmic height metric on positive natural numbers -/

@[simp] theorem heightDist_self (a : ℕ) : heightDist a a = 0 := by
  by_cases ha : a = 0
  · simp [heightDist, ha]
  · simp [heightDist, ha]

theorem heightDist_comm (a b : ℕ) : heightDist a b = heightDist b a := by
  simp only [heightDist, max_comm, Nat.gcd_comm]

theorem heightDist_nonneg {a b : ℕ} (ha : 0 < a) (_hb : 0 < b) :
    0 ≤ heightDist a b := by
  apply Real.log_nonneg
  have hg : (0 : ℝ) < Nat.gcd a b := by exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  apply (one_le_div hg).2
  exact_mod_cast (Nat.gcd_le_left b ha).trans (le_max_left a b)

theorem heightDist_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    0 < heightDist a b := by
  apply Real.log_pos
  have hg : (0 : ℝ) < Nat.gcd a b := by exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  apply (one_lt_div hg).2
  have hga := Nat.gcd_le_left b ha
  have hgb := Nat.gcd_le_right a hb
  have hm : Nat.gcd a b < max a b := by
    have hma := le_max_left a b
    have hmb := le_max_right a b
    omega
  exact_mod_cast hm

@[simp] theorem heightDist_eq_zero_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    heightDist a b = 0 ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    exact (ne_of_gt (heightDist_pos ha hb hab)) h
  · rintro rfl
    exact heightDist_self a

/-- Height is the logarithm of the maximum of the coprime reduced coordinates. -/
theorem heightDist_eq_log_reduced_max {a b : ℕ} (ha : 0 < a) (_hb : 0 < b) :
    heightDist a b =
      Real.log (max (a / Nat.gcd a b) (b / Nat.gcd a b) : ℕ) := by
  have hg : (Nat.gcd a b : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left b ha).ne'
  simp only [heightDist, Nat.cast_max,
    Nat.cast_div (Nat.gcd_dvd_left a b) hg,
    Nat.cast_div (Nat.gcd_dvd_right a b) hg,
    max_div_div_right (show (0 : ℝ) ≤ Nat.gcd a b by positivity)]

/-- The elementary gcd divisibility behind the height triangle inequality. -/
theorem gcd_mul_gcd_dvd (a b c : ℕ) :
    Nat.gcd a b * Nat.gcd b c ∣ b * Nat.gcd a c := by
  rw [← Nat.gcd_mul_left b a c]
  apply Nat.dvd_gcd
  · simpa [mul_comm] using
      Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left b c)
  · exact Nat.mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right b c)

theorem max_mul_le_max_mul_max (a b c : ℕ) :
    max a c * b ≤ max a b * max b c := by
  rcases le_total a c with hac | hca
  · rw [max_eq_right hac, mul_comm c b]
    exact Nat.mul_le_mul (le_max_right a b) (le_max_right b c)
  · rw [max_eq_left hca]
    exact Nat.mul_le_mul (le_max_left a b) (le_max_left b c)

/-- Multiplicative form of the triangle inequality, before taking logarithms. -/
theorem heightRatio_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) :
    ((max a c : ℕ) : ℝ) / Nat.gcd a c ≤
      (((max a b : ℕ) : ℝ) / Nat.gcd a b) * (((max b c : ℕ) : ℝ) / Nat.gcd b c) := by
  have hgab : (0 : ℝ) < Nat.gcd a b := by exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  have hgbc : (0 : ℝ) < Nat.gcd b c := by exact_mod_cast Nat.gcd_pos_of_pos_left c hb
  have hgac : (0 : ℝ) < Nat.gcd a c := by exact_mod_cast Nat.gcd_pos_of_pos_left c ha
  rw [← mul_div_mul_comm, div_le_div_iff₀ hgac (mul_pos hgab hgbc)]
  have hg : Nat.gcd a b * Nat.gcd b c ≤ b * Nat.gcd a c :=
    Nat.le_of_dvd (Nat.mul_pos hb (Nat.gcd_pos_of_pos_left c ha)) (gcd_mul_gcd_dvd a b c)
  have h : max a c * (Nat.gcd a b * Nat.gcd b c) ≤
      (max a b * max b c) * Nat.gcd a c := calc
    _ ≤ max a c * (b * Nat.gcd a c) := Nat.mul_le_mul_left _ hg
    _ = (max a c * b) * Nat.gcd a c := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (max_mul_le_max_mul_max a b c)
  exact_mod_cast h

theorem heightDist_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    heightDist a c ≤ heightDist a b + heightDist b c := by
  have hgab : (0 : ℝ) < Nat.gcd a b := by exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  have hgbc : (0 : ℝ) < Nat.gcd b c := by exact_mod_cast Nat.gcd_pos_of_pos_left c hb
  have hgac : (0 : ℝ) < Nat.gcd a c := by exact_mod_cast Nat.gcd_pos_of_pos_left c ha
  have hab : (0 : ℝ) < (max a b : ℕ) := by exact_mod_cast ha.trans_le (le_max_left a b)
  have hbc : (0 : ℝ) < (max b c : ℕ) := by exact_mod_cast hb.trans_le (le_max_left b c)
  have hac : (0 : ℝ) < (max a c : ℕ) := by exact_mod_cast ha.trans_le (le_max_left a c)
  calc
    heightDist a c ≤ Real.log
        (((max a b : ℕ) : ℝ) / Nat.gcd a b * (((max b c : ℕ) : ℝ) / Nat.gcd b c)) :=
      Real.log_le_log (div_pos hac hgac) (heightRatio_triangle ha hb hc)
    _ = heightDist a b + heightDist b c :=
      Real.log_mul (ne_of_gt (div_pos hab hgab)) (ne_of_gt (div_pos hbc hgbc))

/-! ## Cancellation as a logarithm -/

/-- The prime factorization logarithm formula with any containing finite support. -/
theorem log_nat_eq_sum_of_supported {S : Finset ℕ} {n : ℕ} (hn : Supported S n) :
    Real.log n = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  apply Finset.sum_subset
  · intro p hp
    have hp' := Nat.mem_primeFactors.mp (show p ∈ n.primeFactors from hp)
    exact hn.2 p hp'.1 hp'.2.1
  · intro p _ hp
    simp [Finsupp.notMem_support_iff.mp hp]

/-- A positive divisor of a supported natural number is supported. -/
theorem Supported.of_dvd {S : Finset ℕ} {m n : ℕ} (hn : Supported S n)
    (hm : m ≠ 0) (hmn : m ∣ n) : Supported S m :=
  ⟨hm, fun p hp hpm => hn.2 p hp (hpm.trans hmn)⟩

/-- Cancellation exponents are the factorization of the reduced sum. -/
theorem cancelExp_eq_factorization {a b : ℕ} (ha : 0 < a) (hab : a ≠ b) (p : ℕ) :
    cancelExp p a b = ((a + b) / Nat.gcd (a + b) (Nat.dist a b)).factorization p := by
  rw [cancelExp, if_neg hab, Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Finsupp.tsub_apply, Nat.factorization_gcd (by omega) (Nat.dist_pos_of_ne hab).ne',
    Finsupp.inf_apply]
  omega

/-- The logarithmic cancellation without an explicit prime support. -/
noncomputable def cLog (a b : ℕ) : ℝ :=
  Real.log ((a + b : ℕ) / (Nat.gcd (a + b) (Nat.dist a b) : ℝ))

/-- If all primes of the sum are in `S`, summing cancellation loses no terms. -/
theorem totalCancellation_eq_log {S : Finset ℕ} {a b : ℕ}
    (ha : 0 < a) (_hb : 0 < b) (hab : a ≠ b) (hS : Supported S (a + b)) :
    totalCancellation S a b =
      Real.log ((a + b : ℕ) / (Nat.gcd (a + b) (Nat.dist a b) : ℝ)) := by
  have hs : 0 < a + b := by omega
  have hg : 0 < Nat.gcd (a + b) (Nat.dist a b) := Nat.gcd_pos_of_pos_left _ hs
  have hdvd := Nat.gcd_dvd_left (a + b) (Nat.dist a b)
  have hq : 0 < (a + b) / Nat.gcd (a + b) (Nat.dist a b) :=
    Nat.div_pos (Nat.le_of_dvd hs hdvd) hg
  have hqS : Supported S ((a + b) / Nat.gcd (a + b) (Nat.dist a b)) :=
    hS.of_dvd hq.ne' (Nat.div_dvd_of_dvd hdvd)
  simp only [totalCancellation, cancellation, cancelExp_eq_factorization ha hab]
  rw [← log_nat_eq_sum_of_supported hqS,
    Nat.cast_div hdvd (show (Nat.gcd (a + b) (Nat.dist a b) : ℝ) ≠ 0 by positivity)]

theorem totalCancellation_eq_cLog {S : Finset ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hS : Supported S (a + b)) :
    totalCancellation S a b = cLog a b :=
  totalCancellation_eq_log ha hb hab hS

/-! ## Comparing cancellation and height -/

/-- The original gcd divides the gcd of the sum and difference. -/
theorem gcd_dvd_gcd_add_dist (a b : ℕ) :
    Nat.gcd a b ∣ Nat.gcd (a + b) (Nat.dist a b) := by
  apply Nat.dvd_gcd
  · exact Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  · unfold Nat.dist
    exact Nat.dvd_add
      (Nat.dvd_sub (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
      (Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b))

/-- At most a factor of two remains in the gcd of the sum and difference.
This is the unnormalized version of the coprime sum/difference gcd dividing `2`. -/
theorem gcd_add_dist_dvd_two_gcd (a b : ℕ) :
    Nat.gcd (a + b) (Nat.dist a b) ∣ 2 * Nat.gcd a b := by
  have hs := Nat.gcd_dvd_left (a + b) (Nat.dist a b)
  have hd := Nat.gcd_dvd_right (a + b) (Nat.dist a b)
  rw [← Nat.gcd_mul_left 2 a b]
  rcases le_total a b with hab | hba
  · have hsub : a + b - Nat.dist a b = 2 * a := by
      rw [Nat.dist_eq_sub_of_le hab]
      omega
    have hadd : a + b + Nat.dist a b = 2 * b := by
      rw [Nat.dist_eq_sub_of_le hab]
      omega
    exact Nat.dvd_gcd (hsub ▸ Nat.dvd_sub hs hd) (hadd ▸ Nat.dvd_add hs hd)
  · have hadd : a + b + Nat.dist a b = 2 * a := by
      rw [Nat.dist_eq_sub_of_le_right hba]
      omega
    have hsub : a + b - Nat.dist a b = 2 * b := by
      rw [Nat.dist_eq_sub_of_le_right hba]
      omega
    exact Nat.dvd_gcd (hadd ▸ Nat.dvd_add hs hd) (hsub ▸ Nat.dvd_sub hs hd)

/-- For a coprime pair, the gcd of its sum and difference divides two. -/
theorem coprime_gcd_add_dist_dvd_two {a b : ℕ} (hab : Nat.Coprime a b) :
    Nat.gcd (a + b) (Nat.dist a b) ∣ 2 := by
  simpa only [hab.gcd_eq_one, mul_one] using gcd_add_dist_dvd_two_gcd a b

/-- Distinct positive integers have reduced maximum at least two. -/
theorem two_mul_gcd_le_max {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    2 * Nat.gcd a b ≤ max a b := by
  have hga := Nat.gcd_le_left b ha
  have hgb := Nat.gcd_le_right a hb
  have hma := le_max_left a b
  have hmb := le_max_right a b
  have hdvd : Nat.gcd a b ∣ max a b := by
    rcases le_total a b with h | h
    · simpa only [max_eq_right h] using Nat.gcd_dvd_right a b
    · simpa only [max_eq_left h] using Nat.gcd_dvd_left a b
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k ≠ 0 := by
    intro h
    simp only [h, mul_zero] at hk
    omega
  have hk1 : k ≠ 1 := by
    intro h
    simp only [h, mul_one] at hk
    omega
  have hk2 : 2 ≤ k := by omega
  calc
    2 * Nat.gcd a b = Nat.gcd a b * 2 := Nat.mul_comm _ _
    _ ≤ Nat.gcd a b * k := Nat.mul_le_mul_left _ hk2
    _ = max a b := hk.symm

/-- A square-based logarithmic estimate; no square roots are needed. -/
private theorem log_comparison_of_bounds {H C : ℝ} (hH : 2 ≤ H)
    (hl : (H + 1) / 2 ≤ C) (hu : C ≤ 2 * H) :
    Real.log H / 2 ≤ Real.log C ∧ Real.log C ≤ 2 * Real.log H := by
  have hHpos : 0 < H := by linarith
  have hCpos : 0 < C := by linarith
  have hlo : H ≤ C ^ 2 := by nlinarith [sq_nonneg (C - 1)]
  have hup : C ≤ H ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hH) hHpos.le]
  have hlLog := Real.log_le_log hHpos hlo
  have huLog := Real.log_le_log hCpos hup
  rw [Real.log_pow] at hlLog huLog
  norm_num only [Nat.cast_ofNat] at hlLog huLog
  constructor <;> linarith

/-- The elementary comparison of the two real ratios before taking logarithms. -/
private theorem log_ratio_comparison {M g s d : ℝ} (hg : 0 < g)
    (hM : 2 * g ≤ M) (hslow : M + g ≤ s) (hshigh : s ≤ 2 * M)
    (hdlow : g ≤ d) (hdhigh : d ≤ 2 * g) :
    Real.log (M / g) / 2 ≤ Real.log (s / d) ∧
      Real.log (s / d) ≤ 2 * Real.log (M / g) := by
  have hd : 0 < d := hg.trans_le hdlow
  have hs : 0 ≤ s := by linarith
  apply log_comparison_of_bounds
  · apply (le_div_iff₀ hg).2
    linarith
  · calc
      (M / g + 1) / 2 = (M + g) / (2 * g) := by field_simp
      _ ≤ s / (2 * g) := div_le_div_of_nonneg_right hslow (by positivity)
      _ ≤ s / d := div_le_div_of_nonneg_left hs hd hdhigh
  · calc
      s / d ≤ s / g := div_le_div_of_nonneg_left hs hg hdlow
      _ ≤ (2 * M) / g := div_le_div_of_nonneg_right hshigh hg.le
      _ = 2 * (M / g) := by ring

/-- Cancellation is within a factor of two of the height, independently of support. -/
theorem cLog_compare {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    heightDist a b / 2 ≤ cLog a b ∧ cLog a b ≤ 2 * heightDist a b := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hd : 0 < Nat.gcd (a + b) (Nat.dist a b) :=
    Nat.gcd_pos_of_pos_left _ (by omega)
  have hdlow : Nat.gcd a b ≤ Nat.gcd (a + b) (Nat.dist a b) :=
    Nat.le_of_dvd hd (gcd_dvd_gcd_add_dist a b)
  have hdhigh : Nat.gcd (a + b) (Nat.dist a b) ≤ 2 * Nat.gcd a b :=
    Nat.le_of_dvd (by omega) (gcd_add_dist_dvd_two_gcd a b)
  have hslow : max a b + Nat.gcd a b ≤ a + b := by
    have hga := Nat.gcd_le_left b ha
    have hgb := Nat.gcd_le_right a hb
    omega
  have hshigh : a + b ≤ 2 * max a b := by omega
  apply log_ratio_comparison
  · exact_mod_cast hg
  · exact_mod_cast two_mul_gcd_le_max ha hb hab
  · exact_mod_cast hslow
  · exact_mod_cast hshigh
  · exact_mod_cast hdlow
  · exact_mod_cast hdhigh

/-- Main comparison used by the abstract covering argument. -/
theorem totalCancellation_compare {S : Finset ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hS : Supported S (a + b)) :
    heightDist a b / 2 ≤ totalCancellation S a b ∧
      totalCancellation S a b ≤ 2 * heightDist a b := by
  rw [totalCancellation_eq_cLog ha hb hab hS]
  exact cLog_compare ha hb hab

theorem heightDist_half_le_totalCancellation {S : Finset ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hS : Supported S (a + b)) :
    heightDist a b / 2 ≤ totalCancellation S a b :=
  (totalCancellation_compare ha hb hab hS).1

theorem totalCancellation_le_two_mul_heightDist {S : Finset ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hS : Supported S (a + b)) :
    totalCancellation S a b ≤ 2 * heightDist a b :=
  (totalCancellation_compare ha hb hab hS).2

end Erdos126Proof
