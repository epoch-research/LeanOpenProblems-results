import Submission.ArithmeticDefs

/-!
# Logarithmic arithmetic for the signed prime kernel

This module uses only the arithmetic definitions, independently of the
positive-semidefinite kernel construction. All logarithms below are real.
-/

namespace Erdos126Aux

open scoped BigOperators

/-- Expand a positive integer's logarithm over any finite set containing its primes. -/
lemma log_eq_sum_factorization_of_support {S : Finset ℕ} {n : ℕ}
    (_hn : 0 < n) (hs : n.primeFactors ⊆ S) :
    Real.log (n : ℝ) = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  simp only [Finsupp.sum, Nat.support_factorization]
  apply Finset.sum_subset hs
  intro p _ hp
  have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [hz]

/-- Removing the gcd leaves a primitive pair of height at least zero. -/
lemma pairHeight_nonneg {a b : ℕ} (ha : 0 < a) (_hb : 0 < b) :
    0 ≤ pairHeight a b := by
  unfold pairHeight
  apply sub_nonneg.mpr
  apply Real.log_le_log (by exact_mod_cast Nat.gcd_pos_of_pos_left b ha)
  apply le_trans _ (le_max_left _ _)
  exact_mod_cast Nat.gcd_le_left b ha

@[simp] lemma pairHeight_self (a : ℕ) : pairHeight a a = 0 := by
  simp [pairHeight]

lemma pairHeight_comm (a b : ℕ) : pairHeight a b = pairHeight b a := by
  simp only [pairHeight, max_comm, Nat.gcd_comm]


/-- The common divisor of the sum and distance divides twice the original gcd. -/
lemma gcd_sum_dist_dvd_twice_gcd (a b : ℕ) :
    Nat.gcd (a + b) (Nat.dist a b) ∣ 2 * Nat.gcd a b := by
  have hs := Nat.gcd_dvd_left (a + b) (Nat.dist a b)
  have hd := Nat.gcd_dvd_right (a + b) (Nat.dist a b)
  have hboth : Nat.gcd (a + b) (Nat.dist a b) ∣ 2 * a ∧
      Nat.gcd (a + b) (Nat.dist a b) ∣ 2 * b := by
    rcases le_total a b with hab | hba
    · have hm : a + b - Nat.dist a b = 2 * a := by
        rw [Nat.dist_eq_sub_of_le hab]
        omega
      have hp : a + b + Nat.dist a b = 2 * b := by
        rw [Nat.dist_eq_sub_of_le hab]
        omega
      exact ⟨hm ▸ Nat.dvd_sub hs hd, hp ▸ dvd_add hs hd⟩
    · have hp : a + b + Nat.dist a b = 2 * a := by
        rw [Nat.dist_eq_sub_of_le_right hba]
        omega
      have hm : a + b - Nat.dist a b = 2 * b := by
        rw [Nat.dist_eq_sub_of_le_right hba]
        omega
      exact ⟨hp ▸ dvd_add hs hd, hm ▸ Nat.dvd_sub hs hd⟩
  simpa only [Nat.gcd_mul_left] using Nat.dvd_gcd hboth.1 hboth.2

/-- The integer inequality underlying the logarithmic height comparison. -/
lemma max_mul_gcd_sum_dist_sq_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    max a b * (Nat.gcd (a + b) (Nat.dist a b)) ^ 2 ≤
      (a + b) ^ 2 * Nat.gcd a b := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hd : Nat.gcd (a + b) (Nat.dist a b) ≤ 2 * Nat.gcd a b :=
    Nat.le_of_dvd (by positivity) (gcd_sum_dist_dvd_twice_gcd a b)
  have hs : 4 * max a b * Nat.gcd a b ≤ (a + b) ^ 2 := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      calc
        4 * b * Nat.gcd a b ≤ 4 * b * a :=
          Nat.mul_le_mul_left _ (Nat.gcd_le_left b ha)
        _ = 4 * a * b := by ring
        _ ≤ (a + b) ^ 2 := four_mul_le_sq_add a b
    · rw [max_eq_left hba]
      exact (Nat.mul_le_mul_left (4 * a) (Nat.gcd_le_right a hb)).trans
        (four_mul_le_sq_add a b)
  calc
    max a b * (Nat.gcd (a + b) (Nat.dist a b)) ^ 2 ≤
        max a b * (2 * Nat.gcd a b) ^ 2 := by gcongr
    _ = (4 * max a b * Nat.gcd a b) * Nat.gcd a b := by ring
    _ ≤ (a + b) ^ 2 * Nat.gcd a b := Nat.mul_le_mul_right _ hs

/-- The sum/distance height controls the original pair height, including on the diagonal. -/
lemma pairHeight_le_twice_log_sum_div_gcd_dist {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    pairHeight a b ≤ 2 * (Real.log ((a + b : ℕ) : ℝ) -
      Real.log (Nat.gcd (a + b) (Nat.dist a b) : ℝ)) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hgR : (0 : ℝ) < Nat.gcd a b :=
    by exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  have hdR : (0 : ℝ) < Nat.gcd (a + b) (Nat.dist a b) :=
    by exact_mod_cast Nat.gcd_pos_of_pos_left (Nat.dist a b) (by omega : 0 < a + b)
  have hineq : max (a : ℝ) b * (Nat.gcd (a + b) (Nat.dist a b) : ℝ) ^ 2 ≤
      ((a : ℝ) + b) ^ 2 * (Nat.gcd a b : ℝ) := by
    exact_mod_cast max_mul_gcd_sum_dist_sq_le ha hb
  have hlog := Real.log_le_log (by positivity) hineq
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  unfold pairHeight
  push_cast
  linarith

/-- With a sufficiently large cap, a kernel's negative part measures precisely the
prime exponent lost on taking the gcd of the sum and distance. -/
lemma primeKernel_negPart_eq_factorization_sub {p e a b : ℕ} (hp : p.Prime)
    (hs : 0 < a + b) (hcap : (a + b).factorization p ≤ e) :
    max (-primeKernel p e a b) 0 =
      ((a + b).factorization p -
        (Nat.gcd (a + b) (Nat.dist a b)).factorization p : ℝ) * Real.log (p : ℝ) := by
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  by_cases hd : Nat.dist a b = 0
  · simp only [primeKernel, truncVal, hd, if_neg hs.ne',
      min_eq_right hcap, Nat.gcd_zero_right, sub_self, zero_mul]
    apply max_eq_right
    exact neg_nonpos.mpr (mul_nonneg hlog (sub_nonneg.mpr (by exact_mod_cast hcap)))
  · simp only [primeKernel, truncVal, if_neg hd, if_neg hs.ne', min_eq_right hcap,
      Nat.factorization_gcd hs.ne' hd, Finsupp.inf_apply]
    by_cases hds : (Nat.dist a b).factorization p ≤ (a + b).factorization p
    · simp only [min_eq_right (hds.trans hcap), min_eq_right hds]
      have hnonneg : 0 ≤ -(Real.log (p : ℝ) *
          (((Nat.dist a b).factorization p : ℝ) - ((a + b).factorization p : ℝ))) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hlog
          (sub_nonpos.mpr (by exact_mod_cast hds)))
      rw [max_eq_left hnonneg]
      ring
    · have hsd : (a + b).factorization p ≤ (Nat.dist a b).factorization p := by omega
      simp only [min_eq_left hsd, sub_self, zero_mul]
      apply max_eq_right
      apply neg_nonpos.mpr
      apply mul_nonneg hlog
      apply sub_nonneg.mpr
      exact_mod_cast le_min hcap hsd

/-- The total negative part is the logarithm of the sum after removing its gcd
with the distance. This identity also holds when the two inputs coincide. -/
lemma sum_primeKernel_negPart_eq_log_sub_log_gcd {S : Finset ℕ} {e : ℕ → ℕ}
    {a b : ℕ} (hs : 0 < a + b) (hS : ∀ p ∈ S, p.Prime)
    (hSupport : (a + b).primeFactors ⊆ S)
    (hcap : ∀ p ∈ S, (a + b).factorization p ≤ e p) :
    (∑ p ∈ S, max (-primeKernel p (e p) a b) 0) =
      Real.log ((a + b : ℕ) : ℝ) -
        Real.log (Nat.gcd (a + b) (Nat.dist a b) : ℝ) := by
  have hg := Nat.gcd_pos_of_pos_left (Nat.dist a b) hs
  have hSupportG : (Nat.gcd (a + b) (Nat.dist a b)).primeFactors ⊆ S :=
    (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) hs.ne').trans hSupport
  rw [log_eq_sum_factorization_of_support hs hSupport,
    log_eq_sum_factorization_of_support hg hSupportG, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [primeKernel_negPart_eq_factorization_sub (hS p hp) hs (hcap p hp)]
  ring

/-- Main arithmetic comparison with the negative parts of the signed prime kernels.
No distinctness hypothesis is needed. -/
lemma pairHeight_le_primeKernel_negPart {S : Finset ℕ} {e : ℕ → ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hS : ∀ p ∈ S, p.Prime)
    (hSupport : (a + b).primeFactors ⊆ S)
    (hcap : ∀ p ∈ S, (a + b).factorization p ≤ e p) :
    pairHeight a b ≤ 2 * ∑ p ∈ S, max (-primeKernel p (e p) a b) 0 := by
  rw [sum_primeKernel_negPart_eq_log_sub_log_gcd (by omega) hS hSupport hcap]
  exact pairHeight_le_twice_log_sum_div_gcd_dist ha hb


/-- A single prime-power contribution cannot exceed the logarithm of the integer. -/
lemma factorization_mul_log_le_log {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    (n.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpow : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)

/-- If `p` does not divide the first entry, dividing the second entry by the gcd
retains its full `p`-exponent. -/
lemma factorization_div_gcd_eq_of_not_dvd {p x b : ℕ} (hpx : ¬p ∣ x) :
    (b / Nat.gcd x b).factorization p = b.factorization p := by
  have hpg : ¬p ∣ Nat.gcd x b := fun h => hpx (h.trans (Nat.gcd_dvd_left x b))
  simp [Nat.factorization_div (Nat.gcd_dvd_right x b),
    Nat.factorization_eq_zero_of_not_dvd hpg]

/-- A prime absent from `x` supplies a lower bound for the primitive pair height. -/
lemma factorization_mul_log_le_pairHeight {p x b : ℕ} (hp : p.Prime)
    (hpx : ¬p ∣ x) (hx : 0 < x) (hb : 0 < b) :
    (b.factorization p : ℝ) * Real.log (p : ℝ) ≤ pairHeight x b := by
  have hg : 0 < Nat.gcd x b := Nat.gcd_pos_of_pos_left b hx
  have hgR : (Nat.gcd x b : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hq : 0 < b / Nat.gcd x b := Nat.div_gcd_pos_of_pos_right x hb
  have hw := factorization_mul_log_le_log hp hq
  rw [factorization_div_gcd_eq_of_not_dvd hpx] at hw
  apply hw.trans
  rw [Nat.cast_div (Nat.gcd_dvd_right x b) hgR,
    Real.log_div (by exact_mod_cast hb.ne') hgR]
  unfold pairHeight
  exact sub_le_sub_right (Real.log_le_log (by exact_mod_cast hb) (le_max_right _ _)) _

/-- A diagonal prime-kernel entry is nonnegative; positivity of `a` is not needed. -/
lemma primeKernel_diag_nonneg (p e a : ℕ) (hp : p.Prime) :
    0 ≤ primeKernel p e a a := by
  have ht : truncVal p e (a + a) ≤ e := by
    unfold truncVal
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  simp only [primeKernel, Nat.dist_self]
  change 0 ≤ Real.log (p : ℝ) * ((e : ℝ) - (truncVal p e (a + a) : ℝ))
  exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le))
    (sub_nonneg.mpr (by exact_mod_cast ht))

/-- The cap times the prime logarithm bounds a diagonal entry, even at `a = 0`. -/
lemma primeKernel_diag_le (p e a : ℕ) (hp : p.Prime) :
    primeKernel p e a a ≤ Real.log (p : ℝ) * (e : ℝ) := by
  simp only [primeKernel, Nat.dist_self]
  change Real.log (p : ℝ) * ((e : ℝ) - (truncVal p e (a + a) : ℝ)) ≤ _
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _))
    (Real.log_nonneg (by exact_mod_cast hp.one_le))

end Erdos126Aux
