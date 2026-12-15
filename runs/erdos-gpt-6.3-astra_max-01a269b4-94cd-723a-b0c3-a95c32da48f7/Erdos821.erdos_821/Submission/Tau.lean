import FormalConjecturesUtil

/-! # Divisor counts and bounds on their moments -/

namespace E821

open Finset

noncomputable def tau (n : ℕ) : ℝ := (n.divisors.card : ℝ)

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

theorem tau_one_le {n : ℕ} (h : 0 < n) : 1 ≤ tau n :=
  Nat.one_le_cast.mpr (one_le_card.mpr (Nat.nonempty_divisors.mpr h.ne'))

theorem tau_dvd {d n : ℕ} (h : d ∣ n) (hn : 0 < n) : tau d ≤ tau n :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hn.ne' h))

theorem tau_mul (m n : ℕ) : tau (m * n) ≤ tau m * tau n := by
  unfold tau
  rw [← Nat.cast_mul, Nat.cast_le, ← card_product]
  refine card_le_card_of_surjOn (fun p : ℕ × ℕ ↦ p.1 * p.2) ?_
  intro d hd
  obtain ⟨hd, hmn⟩ := Nat.mem_divisors.mp hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  exact ⟨(a, b), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha, left_ne_zero_of_mul hmn⟩,
    Nat.mem_divisors.mpr ⟨hb, right_ne_zero_of_mul hmn⟩⟩, rfl⟩

theorem tau_sqfree_lower (n : ℕ) (hn : 0 < n) : (2 : ℝ) ^ n.primeFactors.card ≤ tau n := by
  rw [tau, Nat.card_divisors hn.ne']
  norm_cast
  refine pow_card_le_prod _ _ _ fun p hp ↦ ?_
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  exact Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr hp)

/-- Each factor pair of `k` contributes at least `tau k ^ j / k` to the convolution. -/
private theorem tau_harm_pairs (k j : ℕ) :
    tau k ^ (j + 1) / (k : ℝ) ≤
      ∑ p ∈ k.divisorsAntidiagonal, tau p.1 ^ j / (p.1 : ℝ) * (tau p.2 ^ j / (p.2 : ℝ)) := by
  calc
    _ = ∑ _p ∈ k.divisorsAntidiagonal, tau k ^ j / (k : ℝ) := by
      rw [← Nat.map_div_right_divisors, sum_const, card_map, nsmul_eq_mul,
        ← mul_div_assoc, pow_succ']
      rfl
    _ ≤ _ := by
      refine sum_le_sum fun p hp ↦ ?_
      have hpk := (Nat.mem_divisorsAntidiagonal.mp hp).1
      rw [div_mul_div_comm, ← Nat.cast_mul, hpk, ← mul_pow]
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nonneg _) ?_ j) (Nat.cast_nonneg _)
      rw [← hpk]
      exact tau_mul _ _

theorem tau_harm (n j : ℕ) :
    ∑ i ∈ Icc 1 n, tau i ^ j / (i : ℝ) ≤ (1 + Real.log n) ^ (2 ^ j) := by
  induction j with
  | zero =>
    simpa only [pow_zero, pow_one, one_div, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast] using harmonic_le_one_add_log n
  | succ j ih =>
    have hw (i : ℕ) : 0 ≤ tau i ^ j / (i : ℝ) :=
      div_nonneg (pow_nonneg (tau_nonneg i) j) (Nat.cast_nonneg _)
    rw [pow_succ (2 : ℕ), pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun i _ ↦ hw i) ih 2)
    -- Group the full square by product and keep just the fibers with product at most `n`.
    rw [show Icc 1 n = Ioc 0 n from Icc_succ_left_eq_Ioc _ _, sq, sum_mul_sum, ← sum_product']
    refine le_trans ?_ (sum_fiberwise_le_sum_of_sum_fiber_nonneg
      (t := Ioc 0 n) (g := fun p : ℕ × ℕ ↦ p.1 * p.2)
      fun _ _ ↦ sum_nonneg fun p _ ↦ mul_nonneg (hw p.1) (hw p.2))
    refine sum_le_sum fun i hi ↦ ?_
    obtain ⟨hi0, hin⟩ := mem_Ioc.mp hi
    rw [← Nat.divisorsAntidiagonal_eq_prod_filter_of_le hi0.ne' hin]
    exact tau_harm_pairs i j

theorem tau_sum (n j : ℕ) :
    ∑ i ∈ Icc 1 n, tau i ^ j ≤ (n : ℝ) * (1 + Real.log n) ^ (2 ^ j) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_harm n j) (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨hi, hin⟩ := mem_Icc.mp hi
  have hi' : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hi)
  calc
    _ = (i : ℝ) * (tau i ^ j / (i : ℝ)) := (mul_div_cancel₀ _ hi').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hin)
      (div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _))

end E821
