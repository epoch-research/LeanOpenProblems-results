import Submission.Basic

/-! Logarithmic identities and the valuation excess controlling gcd distance. -/

namespace Erdos126

/-- A positive integer with prime support in `S` has logarithm equal to its
weighted sum of prime valuations over `S`. -/
lemma log_eq_sum_padicVal {S : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (h : Supported S m) (hS : ∀ p ∈ S, p.Prime) :
    Real.log (m : ℝ) = ∑ p ∈ S, (padicValNat p m : ℝ) * Real.log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  calc
    ∑ p ∈ m.factorization.support, (m.factorization p : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ S, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      apply Finset.sum_subset
      · exact (supported_iff_primeFactors_subset hm.ne').mp h
      · intro p _ hp
        simp [Finsupp.notMem_support_iff.mp hp]
    _ = ∑ p ∈ S, (padicValNat p m : ℝ) * Real.log (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Nat.factorization_def m (hS p hp)]

/-- Synonym emphasizing the support hypothesis. -/
lemma log_supported_eq_sum {S : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (h : Supported S m) (hS : ∀ p ∈ S, p.Prime) :
    Real.log (m : ℝ) = ∑ p ∈ S, (padicValNat p m : ℝ) * Real.log (p : ℝ) :=
  log_eq_sum_padicVal hm h hS

/-- Restricting the prime-valuation sum of any positive integer cannot exceed
its logarithm. No support hypothesis on the integer is needed. -/
lemma sum_padicVal_log_le_log {S : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hS : ∀ p ∈ S, p.Prime) :
    (∑ p ∈ S, (padicValNat p m : ℝ) * Real.log (p : ℝ)) ≤ Real.log (m : ℝ) := by
  have hU : Supported (S ∪ m.primeFactors) m := by
    intro p hp hpm
    exact Finset.mem_union_right S (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩)
  have hSU : ∀ p ∈ S ∪ m.primeFactors, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hS p hp
    · exact (Nat.mem_primeFactors.mp hp).1
  rw [log_eq_sum_padicVal hm hU hSU]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intro p hp _
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
    exact_mod_cast (hSU p hp).one_lt.le))

/-- The common divisor of a pair is supported whenever its sum is supported. -/
lemma supported_gcd_of_supported_add {S : Finset ℕ} {a b : ℕ}
    (h : Supported S (a + b)) : Supported S (Nat.gcd a b) :=
  h.of_dvd (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))

/-- A common divisor of `a+b` and `2a` divides twice the gcd of `a` and `b`.
This incorporates the possible extra factor at the prime `2`. -/
lemma gcd_add_two_mul_dvd_two_gcd (a b : ℕ) :
    Nat.gcd (a + b) (2 * a) ∣ 2 * Nat.gcd a b := by
  rw [← Nat.gcd_mul_left]
  apply Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
  apply (Nat.dvd_add_iff_right (Nat.gcd_dvd_right (a + b) (2 * a))).mpr
  simpa only [← mul_add] using
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left (a + b) (2 * a)) 2

/-- The primewise valuation bound, including the correction at `2`. -/
lemma padicVal_sum_le_two_gcd_add_excess {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (_hb : 0 < b) :
    padicValNat p (a + b) ≤
      padicValNat p 2 + padicValNat p (Nat.gcd a b) + excess p a b := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hs : 0 < a + b := Nat.add_pos_left ha b
  have h2a : 0 < 2 * a := Nat.mul_pos (by decide) ha
  have h2g : 0 < 2 * Nat.gcd a b := Nat.mul_pos (by decide) hg
  have hd : 0 < Nat.gcd (a + b) (2 * a) := Nat.gcd_pos_of_pos_left _ hs
  have hfac := (Nat.factorization_le_iff_dvd hd.ne' h2g.ne').mpr
    (gcd_add_two_mul_dvd_two_gcd a b) p
  have hmin : min (padicValNat p (a + b)) (padicValNat p (2 * a)) ≤
      padicValNat p 2 + padicValNat p (Nat.gcd a b) := by
    simpa only [Nat.factorization_gcd hs.ne' h2a.ne', Finsupp.inf_apply,
      Nat.factorization_mul (by decide : 2 ≠ 0) hg.ne', Finsupp.add_apply,
      Nat.factorization_def _ hp] using hfac
  unfold excess
  omega

/-- The total excess pays for the logarithm of the sum, after removing the
logarithm of the gcd and the single possible factor `2`. -/
lemma log_sum_le_log_two_add_log_gcd_add_excess {S : Finset ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (h : Supported S (a + b))
    (hS : ∀ p ∈ S, p.Prime) :
    Real.log ((a + b : ℕ) : ℝ) ≤ Real.log 2 + Real.log (Nat.gcd a b : ℝ) +
      ∑ p ∈ S, (excess p a b : ℝ) * Real.log (p : ℝ) := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  rw [log_eq_sum_padicVal (Nat.add_pos_left ha b) h hS]
  calc
    (∑ p ∈ S, (padicValNat p (a + b) : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ S, ((padicValNat p 2 : ℝ) + (padicValNat p (Nat.gcd a b) : ℝ) +
          (excess p a b : ℝ)) * Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
      exact_mod_cast padicVal_sum_le_two_gcd_add_excess (hS p hp) ha hb
    _ = (∑ p ∈ S, (padicValNat p 2 : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ S, (padicValNat p (Nat.gcd a b) : ℝ) * Real.log (p : ℝ)) +
        ∑ p ∈ S, (excess p a b : ℝ) * Real.log (p : ℝ) := by
      simp only [add_mul, Finset.sum_add_distrib]
    _ ≤ Real.log 2 + Real.log (Nat.gcd a b : ℝ) +
        ∑ p ∈ S, (excess p a b : ℝ) * Real.log (p : ℝ) := by
      exact add_le_add (add_le_add
        (sum_padicVal_log_le_log (by decide : 0 < 2) hS)
        (sum_padicVal_log_le_log hg hS)) le_rfl

/-- The arithmetic inequality underlying the normalized logarithmic distance. -/
lemma four_mul_max_mul_gcd_le_add_sq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    4 * ((max a b : ℕ) : ℝ) * (Nat.gcd a b : ℝ) ≤ ((a : ℝ) + (b : ℝ)) ^ 2 := by
  have hga : (Nat.gcd a b : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast Nat.gcd_le_left b ha
  have hgb : (Nat.gcd a b : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast Nat.gcd_le_right a hb
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ)),
      mul_le_mul_of_nonneg_left hga (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  · rw [max_eq_left hba]
    nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ)),
      mul_le_mul_of_nonneg_left hgb (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]

/-- The logarithmic gcd distance is at most twice the total valuation excess.
The statement remains true even when `a = b`. -/
lemma log_gcd_distance_le_excess_of_pos {S : Finset ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (h : Supported S (a + b))
    (hS : ∀ p ∈ S, p.Prime) :
    Real.log ((max a b / Nat.gcd a b : ℕ) : ℝ) ≤
      2 * ∑ p ∈ S, (excess p a b : ℝ) * Real.log (p : ℝ) := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hm : 0 < max a b := lt_of_lt_of_le ha (le_max_left a b)
  have hgR : (0 : ℝ) < (Nat.gcd a b : ℝ) := by exact_mod_cast hg
  have hmR : (0 : ℝ) < ((max a b : ℕ) : ℝ) := by exact_mod_cast hm
  have hdvd : Nat.gcd a b ∣ max a b := by
    rcases le_total a b with hab | hba
    · simpa only [max_eq_right hab] using Nat.gcd_dvd_right a b
    · simpa only [max_eq_left hba] using Nat.gcd_dvd_left a b
  have hlog := Real.log_le_log
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hmR) hgR)
    (four_mul_max_mul_gcd_le_add_sq ha hb)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
    have hpow := Real.log_pow (2 : ℝ) 2
    norm_num at hpow
    exact hpow
  rw [Real.log_mul (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hmR.ne') hgR.ne',
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hmR.ne', hlog4, Real.log_pow] at hlog
  have hsum := log_sum_le_log_two_add_log_gcd_add_excess ha hb h hS
  rw [Nat.cast_add] at hsum
  rw [Nat.cast_div_charZero hdvd, Real.log_div hmR.ne' hgR.ne']
  norm_num only [Nat.cast_ofNat] at hlog
  linarith

/-- Interface for the distance estimate on distinct members of a positive clique. -/
lemma log_gcd_distance_le_excess {S : Finset ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (_hab : a ≠ b) (h : Supported S (a + b))
    (hS : ∀ p ∈ S, p.Prime) :
    Real.log ((max a b / Nat.gcd a b : ℕ) : ℝ) ≤
      2 * ∑ p ∈ S, (excess p a b : ℝ) * Real.log (p : ℝ) :=
  log_gcd_distance_le_excess_of_pos ha hb h hS

end Erdos126
