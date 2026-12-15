import FormalConjecturesUtil

/-!
# Mass estimates for a shifted upper sieve

The logarithmic first moment of the subset weights controls the loss from
truncating the sieve. A finite harmonic sieve bounds the Euler product.
-/

open Finset Real

namespace Erdos5.Sift

/-- Each prime `p ≤ R` occurs at least `R / (2p)` times in `R!`. -/
lemma prime_log_sum {F : Finset ℕ} {R : ℕ} (hR : 1 < R)
    (hF : ∀ p ∈ F, Nat.Prime p ∧ p ≤ R) :
    ∑ p ∈ F, log (p : ℝ) / p ≤ 2 * log R := by
  have hsub : F ⊆ R.factorial.primeFactors := by
    intro p hp
    obtain ⟨h, hpR⟩ := hF p hp
    exact Nat.mem_primeFactors.mpr ⟨h, Nat.dvd_factorial h.pos hpR, R.factorial_ne_zero⟩
  apply (mul_le_mul_iff_right₀ (show 0 < (R : ℝ) by positivity)).mp
  calc
    _ ≤ 2 * log (R.factorial : ℝ) := by
      rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, mul_sum, mul_sum]
      refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hsub ?_)
      · intro p hp
        obtain ⟨h, hpR⟩ := hF p hp
        have he : R / p ≤ R.factorial.factorization p := by
          rw [Nat.factorization_factorial h (show Nat.log p R < Nat.log p R + 2 by omega)]
          simpa only [pow_one] using single_le_sum (f := fun i => R / p ^ i)
            (s := Ico 1 (Nat.log p R + 2)) (fun _ _ => Nat.zero_le _) (a := 1) (by simp)
        have hdiv : (R : ℝ) / p ≤ 2 * R.factorial.factorization p := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr h.pos)]
          have hq := Nat.div_pos hpR h.pos
          exact_mod_cast calc
            R ≤ p * (R / p + 1) := (Nat.lt_mul_div_succ R h.pos).le
            _ ≤ p * (2 * R.factorial.factorization p) := Nat.mul_le_mul_left _ (by omega)
            _ = _ := mul_comm ..
        rw [← mul_div_assoc, mul_comm (R : ℝ), mul_div_assoc, mul_comm (log _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hdiv (log_natCast_nonneg _)
      · intro p _ _
        exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
    _ ≤ 2 * log ((R : ℝ) ^ R) := mul_le_mul_of_nonneg_left
      (log_le_log (Nat.cast_pos.mpr R.factorial_pos) (by exact_mod_cast Nat.factorial_le_pow R))
      (by norm_num)
    _ = _ := by rw [log_pow]; ring

/-- Expand the first moment by separating the subsets containing the new prime. -/
private lemma log_moment (F : Finset ℕ) (r g : ℕ → ℝ)
    (hg : ∀ p ∈ F, (1 + r p) * g p = r p * log p) :
    ∑ A ∈ F.powerset, (∏ p ∈ A, r p) * (∑ p ∈ A, log (p : ℝ)) =
      (∏ p ∈ F, (1 + r p)) * ∑ p ∈ F, g p := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p F hp ih =>
    have h := ih fun q hq => hg q (mem_insert_of_mem hq)
    have hi := hg p (mem_insert_self ..)
    have hsplit :
        ∑ A ∈ F.powerset, (∏ q ∈ insert p A, r q) * (∑ q ∈ insert p A, log (q : ℝ)) =
          r p * log p * (∑ A ∈ F.powerset, ∏ q ∈ A, r q) +
          r p * ∑ A ∈ F.powerset, (∏ q ∈ A, r q) * (∑ q ∈ A, log (q : ℝ)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun A hA => ?_
      have hpA := notMem_mono (mem_powerset.mp hA) hp
      rw [prod_insert hpA, sum_insert hpA]
      ring
    rw [sum_powerset_insert hp, hsplit, h, ← prod_one_add, prod_insert hp, sum_insert hp, ← hi]
    ring

/-- Markov's inequality at twice the upper bound on the mean log product. -/
lemma half_mass {F : Finset ℕ} {R : ℕ} (hR : 1 < R) (r g : ℕ → ℝ)
    (hr : ∀ p ∈ F, 0 < p ∧ 0 ≤ r p)
    (hg : ∀ p ∈ F, (1 + r p) * g p = r p * log p)
    (hs : ∑ p ∈ F, g p ≤ 6 * log R) :
    ∏ p ∈ F, (1 + r p) ≤ 2 * ∑ A ∈ F.powerset with (∏ p ∈ A, p) ≤ R^12, ∏ p ∈ A, r p := by
  have hm := (log_moment F r g hg).trans_le (mul_le_mul_of_nonneg_left hs
    (prod_nonneg fun p hp => add_nonneg zero_le_one (hr p hp).2))
  rw [prod_one_add] at hm ⊢
  let w (A : Finset ℕ) := ∏ p ∈ A, r p
  have htail : (∑ A ∈ F.powerset with ¬ (∏ p ∈ A, p) ≤ R^12, w A) * (12 * log R) ≤
      (∑ A ∈ F.powerset, w A) * (6 * log R) := by
    refine le_trans ?_ hm
    rw [sum_mul, sum_filter]
    refine sum_le_sum fun A hA => ?_
    have ha (p) (hp : p ∈ A) := hr p (mem_powerset.mp hA hp)
    have hw : 0 ≤ w A := prod_nonneg fun p hp => (ha p hp).2
    split_ifs with h
    · exact mul_nonneg hw (sum_nonneg fun p _ => log_natCast_nonneg p)
    · refine mul_le_mul_of_nonneg_left ?_ hw
      have hn : ∀ p ∈ A, (p : ℝ) ≠ 0 := fun p hp => (Nat.cast_pos.mpr (ha p hp).1).ne'
      have hl := log_le_log (show 0 < ((R^12 : ℕ) : ℝ) by positivity)
        (Nat.cast_le.mpr (le_of_not_ge h))
      simpa only [Nat.cast_pow, log_pow, Nat.cast_ofNat, Nat.cast_prod, log_prod hn] using hl
  have he := sum_filter_add_sum_filter_not F.powerset (fun A => (∏ p ∈ A, p) ≤ R^12) w
  apply (mul_le_mul_iff_left₀ (log_pos (show 1 < (R : ℝ) by exact_mod_cast hR))).mp
  linarith only [htail, congrArg (· * log R) he]

private lemma euler_nonneg {p : ℕ} (hp : Nat.Prime p) : 0 ≤ 1 - 1 / (p : ℝ) :=
  sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr hp.one_lt.le) (Nat.cast_nonneg p))

/-- The truncated sieve mass compensates for the Euler factors up to a factor of two. -/
theorem mass_lower {F : Finset ℕ} {R k : ℕ} (hR : 1 < R) (hk : k ≤ 3)
    (hF : ∀ p ∈ F, Nat.Prime p ∧ 6 < p ∧ p ≤ R) :
    1 ≤ 2 * (∑ A ∈ F.powerset.filter (fun A => (∏ p ∈ A, p) ≤ R^12),
      ∏ p ∈ A, (k : ℝ) / ((p : ℝ) - k)) * ∏ p ∈ F, (1 - 1 / (p : ℝ)) ^ k := by
  let r (p : ℕ) := (k : ℝ) / ((p : ℝ) - k)
  have hpk (p) (hp : p ∈ F) : 0 < (p : ℝ) - k := by
    have := (hF p hp).2.1
    exact sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  have hr (p) (hp : p ∈ F) : 0 ≤ r p := div_nonneg (Nat.cast_nonneg _) (hpk p hp).le
  have he (p) (hp : p ∈ F) : (1 + r p) * ((k : ℝ) / p) = r p := by
    have hsub := hpk p hp
    have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (hF p hp).1.pos
    dsimp [r]
    field_simp
    ring
  have hprod : 1 ≤ (∏ p ∈ F, (1 + r p)) * ∏ p ∈ F, (1 - 1 / (p : ℝ)) ^ k := by
    rw [← prod_mul_distrib]
    refine one_le_prod fun p hp => ?_
    calc
      1 = (1 + r p) * (1 - (k : ℝ) / p) := by rw [mul_sub, he p hp]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (add_nonneg zero_le_one (hr p hp))
        have h : -2 ≤ -(1 / (p : ℝ)) := by linarith [euler_nonneg (hF p hp).1]
        simpa only [sub_eq_add_neg, mul_neg, ← mul_div_assoc, mul_one] using one_add_mul_le_pow h k
  refine hprod.trans (mul_le_mul_of_nonneg_right ?_
    (prod_nonneg fun p hp => pow_nonneg (euler_nonneg (hF p hp).1) k))
  refine half_mass hR r (fun p => (k : ℝ) / p * log p)
    (fun p hp => ⟨(hF p hp).1.pos, hr p hp⟩) ?_ ?_
  · intro p hp
    rw [← mul_assoc, he p hp]
  · simp_rw [div_mul_eq_mul_div, mul_div_assoc, ← mul_sum]
    calc
      _ ≤ (k : ℝ) * (2 * log R) := mul_le_mul_of_nonneg_left
        (prime_log_sum hR fun p hp => ⟨(hF p hp).1, (hF p hp).2.2⟩) (Nat.cast_nonneg _)
      _ ≤ 3 * (2 * log R) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
        (mul_nonneg (by norm_num) (log_natCast_nonneg _))
      _ = _ := by ring

/-- Removing multiples of `q` costs at most `1/q` of the current harmonic mass:
for each removed `n`, the quotient `n / q` also survived all earlier primes. -/
private lemma harmonic_sieve (R : ℕ) (F : Finset ℕ) (hF : ∀ p ∈ F, Nat.Prime p) :
    log R * (∏ p ∈ F, (1 - 1 / (p : ℝ))) ≤
      ∑ n ∈ Icc 1 R with ∀ p ∈ F, ¬ p ∣ n, (n : ℝ)⁻¹ := by
  induction F using Finset.induction_on with
  | empty =>
    simpa [harmonic_eq_sum_Icc] using log_le_harmonic_floor R (Nat.cast_nonneg R)
  | @insert q F hq ih =>
    have hprime := hF q (mem_insert_self ..)
    rw [prod_insert hq, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (ih fun p hp => hF p (mem_insert_of_mem hp))
      (euler_nonneg hprime)).trans ?_
    let S := (Icc 1 R).filter fun n => ∀ p ∈ F, ¬ p ∣ n
    have hfilter : ((Icc 1 R).filter fun n => ∀ p ∈ insert q F, ¬ p ∣ n) =
        S.filter (fun n => ¬ q ∣ n) := by
      ext n
      simp [S, and_assoc, and_left_comm, and_comm]
    have hsub : S.filter (q ∣ ·) ⊆ S.image (q * ·) := by
      intro n hn
      obtain ⟨hnS, hd⟩ := mem_filter.mp hn
      obtain ⟨hnR, hs⟩ := mem_filter.mp hnS
      obtain ⟨hn1, hnR⟩ := mem_Icc.mp hnR
      refine mem_image.mpr ⟨n / q, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩,
        Nat.mul_div_cancel' hd⟩
      · exact Nat.div_pos (Nat.le_of_dvd hn1 hd) hprime.pos
      · exact (Nat.div_le_self n q).trans hnR
      · exact fun p hp hd' => hs p hp (hd'.trans (Nat.div_dvd_of_dvd hd))
    have hm : ∑ n ∈ S with q ∣ n, (n : ℝ)⁻¹ ≤ 1 / (q : ℝ) * ∑ n ∈ S, (n : ℝ)⁻¹ := by
      refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans_eq ?_
      rw [sum_image (mul_right_injective₀ hprime.ne_zero).injOn, mul_sum]
      simp only [Nat.cast_mul, mul_inv, one_div]
    rw [hfilter, sub_mul, one_mul, sub_le_iff_le_add, add_comm]
    exact (sum_filter_add_sum_filter_not S (q ∣ ·) (fun n => (n : ℝ)⁻¹)).symm.le.trans
      (add_le_add hm le_rfl)

/-- Sieving by all the primes through `R` leaves only `1`. -/
theorem euler_bound {R : ℕ} (hR : 1 < R) :
    log (R : ℝ) * (∏ p ∈ (range (R+1)).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤ 1 := by
  let F := (range (R+1)).filter Nat.Prime
  have hF : ∀ p ∈ F, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
  refine (harmonic_sieve R F hF).trans ?_
  rw [sum_eq_single_of_mem 1 ?_ ?_]
  · simp
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hR.le⟩, fun p hp => (hF p hp).not_dvd_one⟩
  · intro n hn hne
    obtain ⟨hnR, hs⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnR⟩ := mem_Icc.mp hnR
    have hp : n.minFac ∈ F := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.minFac_le hn1).trans hnR)), Nat.minFac_prime hne⟩
    exact (hs n.minFac hp (Nat.minFac_dvd n)).elim

end Erdos5.Sift
