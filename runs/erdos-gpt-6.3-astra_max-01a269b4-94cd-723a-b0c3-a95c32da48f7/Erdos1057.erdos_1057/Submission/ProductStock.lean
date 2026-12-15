import Submission.PrimeIntervals

namespace Erdos1057

open Finset Filter

open Chebyshev in
private lemma stock_primes :
    ∀ᶠ n : ℕ in atTop, ∃ P : Finset ℕ, (n : ℝ) ≤ 32 * P.card * Real.log n ∧
      ∀ p ∈ P, p.Prime ∧ n < p * 4 ∧ p ≤ n := by
  filter_upwards [eventually_theta_gap] with n hgap
  let y := n / 4
  let P := n.primesLE \ y.primesLE
  have hP : ∀ p ∈ P, p.Prime ∧ n < p * 4 ∧ p ≤ n := by
    intro p hp
    obtain ⟨hpn, hpy⟩ := mem_sdiff.mp hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hpn
    have : ¬ p ≤ y := fun h ↦ hpy (Nat.mem_primesLE.mpr ⟨h, hprime⟩)
    exact ⟨hprime, by omega, hle⟩
  refine ⟨P, (hgap y (by omega)).trans ?_, hP⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log,
    ← sum_sdiff_eq_sub (Nat.primesLE_mono (show y ≤ n by omega)), ← nsmul_eq_mul]
  refine sum_le_card_nsmul P _ _ fun p hp ↦ Real.log_le_log ?_ ?_
  · exact_mod_cast (hP p hp).1.pos
  · exact_mod_cast (hP p hp).2.2

/-- Once there are at least `2 * t` primes, each factor in the falling factorial
is at least half the prime count. The logarithms absorb the constants and `t!`. -/
private lemma stock_choose (t : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (n : ℝ) ≤ 32 * m * Real.log n →
      (n : ℝ) ^ t ≤ (1 + Real.log n) ^ (3 * t) * (m.choose t : ℝ) := by
  have hsmall := (Real.isLittleO_log_id_atTop.const_mul_left (64 * (t : ℝ))).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (64 + (t : ℝ)))] with n hs hlog
  change 64 + (t : ℝ) ≤ Real.log n at hlog
  intro m hm
  have ht₀ := Nat.cast_nonneg (α := ℝ) t
  have hl : 0 < Real.log n := by linarith only [ht₀, hlog]
  have htm : 2 * t ≤ m := by
    have hs' : 64 * (t : ℝ) * Real.log n ≤ n := by
      exact (Real.le_norm_self _).trans (hs.trans (Real.norm_of_nonneg (Nat.cast_nonneg n)).le)
    have : 2 * (t : ℝ) ≤ m := by
      apply (mul_le_mul_iff_left₀ hl).mp
      linarith only [hs', hm]
    exact_mod_cast this
  have hhalf : (m : ℝ) ≤ 2 * ((m + 1 - t : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 2 * (m + 1 - t) by omega)
  have hbase : (n : ℝ) ≤ 64 * Real.log n * ((m + 1 - t : ℕ) : ℝ) := by
    linarith only [hm, mul_le_mul_of_nonneg_right hhalf hl.le]
  have hc : (m + 1 - t) ^ t ≤ t ^ t * m.choose t := by
    have h := m.pow_sub_le_descFactorial t
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    exact h.trans (Nat.mul_le_mul_right _ t.factorial_le_pow)
  calc
    _ ≤ (64 * Real.log n * ((m + 1 - t : ℕ) : ℝ)) ^ t :=
      pow_le_pow_left₀ (by positivity) hbase t
    _ ≤ (64 * Real.log n) ^ t * ((t : ℝ) ^ t * (m.choose t : ℝ)) := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hc
    _ = (64 * Real.log n * t) ^ t * (m.choose t : ℝ) := by rw [← mul_assoc, ← mul_pow]
    _ ≤ _ := by
      rw [pow_mul, pow_succ _ 2, sq]
      gcongr <;> linarith only [hlog, ht₀]

/-- Products of `t` distinct primes from `(n / 4, n]` give a large stock of
integers near `n ^ t`, including the empty product when `t = 0`. -/
theorem product_stock (t : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ,
      (n : ℝ) ^ t ≤ (1 + Real.log n) ^ (3 * t) * (S.card : ℝ) ∧
      ∀ z ∈ S, 0 < z ∧ z ≤ n ^ t ∧ n ^ t ≤ z * 4 ^ t ∧
        ∀ p : ℕ, p.Prime → p ∣ z → n < p * 4 ∧ p ≤ n := by
  filter_upwards [stock_primes, stock_choose t] with n hn hc
  obtain ⟨P, hcard, hP⟩ := hn
  let f := fun A : Finset ℕ ↦ ∏ p ∈ A, p
  have hf {A : Finset ℕ} (hA : A ∈ P.powersetCard t) : (f A).primeFactors = A :=
    Nat.primeFactors_prod fun p hp ↦ (hP p ((mem_powersetCard.mp hA).1 hp)).1
  refine ⟨(P.powersetCard t).image f, ?_, ?_⟩
  · have hinj : Set.InjOn f ↑(P.powersetCard t) := by
      intro A hA B hB heq
      exact (hf hA).symm.trans ((congrArg Nat.primeFactors heq).trans (hf hB))
    rw [card_image_iff.mpr hinj, card_powersetCard]
    exact hc P.card hcard
  · intro z hz
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hz
    obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hA
    have hpos : 0 < f A := prod_pos fun p hp ↦ (hP p (hsub hp)).1.pos
    refine ⟨hpos, ?_, ?_, ?_⟩
    · calc
        f A ≤ ∏ _p ∈ A, n := prod_le_prod' fun p hp ↦ (hP p (hsub hp)).2.2
        _ = n ^ t := by rw [prod_const, hsize]
    · calc
        n ^ t = ∏ _p ∈ A, n := by rw [prod_const, hsize]
        _ ≤ ∏ p ∈ A, p * 4 := prod_le_prod' fun p hp ↦ (hP p (hsub hp)).2.1.le
        _ = f A * 4 ^ t := by rw [prod_mul_distrib, prod_const, hsize]
    · intro p hp hd
      have hmem : p ∈ (f A).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hpos.ne'⟩
      rw [hf hA] at hmem
      exact (hP p (hsub hmem)).2

end Erdos1057
