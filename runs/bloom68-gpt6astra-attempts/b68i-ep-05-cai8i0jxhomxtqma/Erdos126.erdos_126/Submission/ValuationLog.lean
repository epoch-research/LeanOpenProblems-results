import Submission.Framework

/-!
# Logarithms and the arithmetic pair cost

Pointwise bounds and finite prime-factorization identities used by the
valuation-energy estimate. No smoothness of either summand is assumed.
-/

namespace SumSupport

open scoped BigOperators

lemma cost_nonneg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ cost a b := by
  have hs : 0 < a + b := by omega
  have hg := Nat.gcd_pos_of_pos_left (Nat.dist a b) hs
  have hle := Nat.le_of_dvd hs (Nat.gcd_dvd_left (a + b) (Nat.dist a b))
  exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hg) (by exact_mod_cast hle))

lemma log_two_le_cost {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.log 2 ≤ cost a b := by
  let g := Nat.gcd (a + b) (Nat.dist a b)
  have hs : 0 < a + b := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hs
  have hdist : 0 < Nat.dist a b := Nat.dist_pos_of_ne hab
  have hgl : g < a + b := by
    have hle := Nat.le_of_dvd hdist (Nat.gcd_dvd_right (a + b) (Nat.dist a b))
    have hlt : Nat.dist a b < a + b := by unfold Nat.dist; omega
    exact hle.trans_lt hlt
  have htwo : 2 * g ≤ a + b := by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left (a + b) (Nat.dist a b)
    change a + b = g * k at hk
    have hk2 : 2 ≤ k := by nlinarith
    nlinarith
  have hlog : Real.log (2 * (g : ℝ)) ≤ Real.log ((a + b : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast htwo)
  rw [Real.log_mul (by norm_num) (by positivity)] at hlog
  change Real.log 2 ≤ Real.log ((a + b : ℕ) : ℝ) - Real.log (g : ℝ)
  linarith

/-- The common divisor of a sum and difference divides twice the original gcd. -/
lemma gcd_add_dist_dvd_two_gcd (a b : ℕ) :
    Nat.gcd (a + b) (Nat.dist a b) ∣ 2 * Nat.gcd a b := by
  have hs := Nat.gcd_dvd_left (a + b) (Nat.dist a b)
  have hd := Nat.gcd_dvd_right (a + b) (Nat.dist a b)
  have hda : Nat.gcd (a + b) (Nat.dist a b) ∣ 2 * a := by
    rcases le_total a b with h | h
    · convert Nat.dvd_sub hs hd using 1
      rw [Nat.dist_eq_sub_of_le h]
      omega
    · convert Nat.dvd_add hs hd using 1
      rw [Nat.dist_eq_sub_of_le_right h]
      omega
  have hdb : Nat.gcd (a + b) (Nat.dist a b) ∣ 2 * b := by
    rcases le_total a b with h | h
    · convert Nat.dvd_add hs hd using 1
      rw [Nat.dist_eq_sub_of_le h]
      omega
    · convert Nat.dvd_sub hs hd using 1
      rw [Nat.dist_eq_sub_of_le_right h]
      omega
  simpa only [Nat.gcd_mul_left] using Nat.dvd_gcd hda hdb

/-- The gcd-sensitive pointwise bound; it also holds on the diagonal. -/
lemma log_sub_gcd_le_cost {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (a : ℝ) - Real.log (Nat.gcd a b : ℝ) - Real.log 2 ≤ cost a b := by
  have hs : 0 < a + b := by omega
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hd := Nat.gcd_pos_of_pos_left (Nat.dist a b) hs
  have hle := Nat.le_of_dvd (by omega : 0 < 2 * Nat.gcd a b)
    (gcd_add_dist_dvd_two_gcd a b)
  have hlogd : Real.log (Nat.gcd (a + b) (Nat.dist a b) : ℝ) ≤
      Real.log (2 * (Nat.gcd a b : ℝ)) :=
    Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast hle)
  rw [Real.log_mul (by norm_num) (by positivity)] at hlogd
  have hloga : Real.log (a : ℝ) ≤ Real.log ((a + b : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (Nat.le_add_right a b))
  unfold cost
  linarith

namespace Valuation

/-- Recover the logarithm of a positive natural number from its factorization. -/
lemma log_eq_sum_primeFactors {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  rw [hprod, Real.log_prod]
  · simp only [Real.log_pow]
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

lemma log_eq_sum_factorization (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0)
    (hs : Supported S n) :
    Real.log (n : ℝ) = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  rw [log_eq_sum_primeFactors hn]
  apply Finset.sum_subset hs.primeFactors_subset
  intro p _ hp
  have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [hz]

lemma sum_factorization_log_le (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ)) ≤ Real.log (n : ℝ) := by
  have hs : Supported (S ∪ n.primeFactors) n :=
    supported_of_primeFactors_subset hn Finset.subset_union_right
  rw [log_eq_sum_factorization _ hn hs]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intro p _ _
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

/-- Subtraction of the gcd valuation is the negative part of the valuation difference. -/
lemma negPart_sub_eq (l x y : ℝ) (hl : 0 ≤ l) :
    max (-(l * (y - x))) 0 = (x - min x y) * l := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, sub_self, zero_mul, max_eq_right]
    exact neg_nonpos.mpr (mul_nonneg hl (sub_nonneg.mpr h))
  · rw [min_eq_right h, max_eq_left]
    · ring
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr h))

lemma cost_eq_sum_negPart (S : Finset ℕ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hs : Supported S (a + b)) :
    cost a b = ∑ p ∈ S,
      max (-(Real.log (p : ℝ) *
        ((Nat.dist a b).factorization p - ((a + b).factorization p : ℝ)))) 0 := by
  have hsum : a + b ≠ 0 := by omega
  have hdist : Nat.dist a b ≠ 0 := (Nat.dist_pos_of_ne hab).ne'
  have hg : Nat.gcd (a + b) (Nat.dist a b) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (by omega : 0 < a + b)).ne'
  rw [cost, log_eq_sum_factorization S hsum hs,
    log_eq_sum_factorization S hg (hs.of_dvd (Nat.gcd_dvd_left _ _)),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [negPart_sub_eq _ _ _ (Real.log_natCast_nonneg p),
    Nat.factorization_gcd hsum hdist, Finsupp.inf_apply]
  simp only [Nat.cast_min]
  ring

/-- An integer cutoff, with the value at zero interpreted as the cutoff itself. -/
noncomputable def count (p K n : ℕ) : ℝ :=
  ∑ e ∈ Finset.range K, if p ^ (e + 1) ∣ n then 1 else 0

lemma count_nonneg (p K n : ℕ) : 0 ≤ count p K n := by
  unfold count
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

lemma count_le (p K n : ℕ) : count p K n ≤ K := by
  calc
    count p K n ≤ ∑ _e ∈ Finset.range K, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      split_ifs <;> norm_num
    _ = K := by simp

@[simp] lemma count_zero (p K : ℕ) : count p K 0 = K := by simp [count]

lemma count_eq_factorization {p K n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hK : padicValNat p n ≤ K) : count p K n = n.factorization p := by
  have hf : {e ∈ Finset.range K | e + 1 ≤ padicValNat p n} =
      Finset.range (padicValNat p n) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [count, padicValNat_dvd_iff_le_of_ne_one hp.ne_one hn,
    Finset.sum_boole, hf, Finset.card_range, Nat.factorization_def _ hp]

lemma count_log_cutoff {p n N : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hN : n ≤ N) :
    count p (Nat.log p N) n = n.factorization p :=
  count_eq_factorization hp hn ((padicValNat_le_nat_log n).trans (Nat.log_monotone hN))

lemma log_cutoff_mul_log_le {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) :
    (Nat.log p N : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
  have hpow : (p : ℝ) ^ Nat.log p N ≤ N := by
    exact_mod_cast Nat.pow_log_le_self p hN
  simpa only [Real.log_pow] using
    Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) hpow

end Valuation

end SumSupport
