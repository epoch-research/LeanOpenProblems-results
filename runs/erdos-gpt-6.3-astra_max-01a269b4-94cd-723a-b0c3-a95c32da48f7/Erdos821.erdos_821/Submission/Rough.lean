import Submission.Survey

/-! Divisor bounds for the truncated roughness sieve and the light coefficients. -/
namespace E821.Frame
open Finset Real
open scoped ArithmeticFunction Classical

private lemma mu_dvd_bound (S : Finset ℕ) (n : ℕ) (hn : 0 < n) :
    |∑ d ∈ S, if d ∣ n then mu d else 0| ≤ tau n := by
  have hs : S.filter (· ∣ n) ⊆ n.divisors := fun _ hd =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn.ne'⟩
  rw [← sum_filter]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 1 (fun d _ => mu_le d)).trans ?_)
  rw [nsmul_eq_mul, mul_one, tau]
  exact Nat.cast_le.mpr (card_le_card hs)

theorem mask'_bound (a : Frame) (n : ℕ) (hn : 0 < n) : |a.mask' n| ≤ tau n :=
  mu_dvd_bound a.sieve n hn

theorem muLow_bound (a : Frame) (n : ℕ) (hn : 0 < n) : |a.muLow n| ≤ tau n :=
  mu_dvd_bound (Icc 1 a.U) n hn

/-- With at most `a.t` distinct prime factors, the cutoff keeps every divisor
of the gcd of `n` with the primorial. -/
private lemma mask_eq_of_card_le (a : Frame) (n : ℕ) (hn : 0 < n)
    (ht : n.primeFactors.card ≤ a.t) : a.mask n = a.mask' n := by
  have hs : a.sieve.filter (· ∣ n) = (Nat.gcd (primorial a.Y) n).divisors := by
    ext d
    rw [sieve, mem_filter, mem_filter, Nat.mem_divisors,
      and_iff_left (Nat.gcd_pos_of_pos_right _ hn).ne', Nat.dvd_gcd_iff, and_assoc]
    apply and_iff_right_of_imp
    rintro ⟨hd, hdn⟩
    refine mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdn hn, ?_⟩
    have hsq := Squarefree.squarefree_of_dvd hd (squarefree_primorial a.Y)
    have hc := (card_le_card (Nat.primeFactors_mono hdn hn.ne')).trans ht
    calc
      d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
      _ ≤ a.Y ^ d.primeFactors.card := prod_le_pow_card _ _ _ fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).dvd_primorial_iff.mp
          ((Nat.dvd_of_mem_primeFactors hp).trans hd)
      _ ≤ _ := Nat.pow_le_pow_right a.ypos hc
  have hr : rough a.Y n ↔ Nat.gcd (primorial a.Y) n = 1 := by
    rw [← Nat.coprime_iff_gcd_eq_one]
    constructor
    · intro h
      exact Nat.coprime_of_dvd fun p hp hd => h.2 p hp (hp.dvd_primorial_iff.mp hd)
    · intro h
      exact ⟨hn, fun p hp hy hd =>
        Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hp.dvd_primorial_iff.mpr hy) hd h⟩
  rw [mask', ← sum_filter, hs, mu_sum, mask]
  simp only [hr]

theorem mask_error (a : Frame) (n : ℕ) (hn : 0 < n) :
    |a.mask n - a.mask' n| ≤ 2*tau n^2/2^a.t := by
  rcases le_total n.primeFactors.card a.t with ht | ht
  · rw [a.mask_eq_of_card_le n hn ht, sub_self, abs_zero]
    positivity
  have hτ : (2 : ℝ)^a.t ≤ tau n :=
    (pow_le_pow_right₀ one_le_two ht).trans (tau_sqfree_lower n hn)
  have hm : |a.mask n| ≤ 1 := by unfold mask; split <;> simp
  refine (abs_sub ..).trans ((add_le_add (hm.trans (tau_one_le hn)) (a.mask'_bound n hn)).trans ?_)
  rw [← two_mul, le_div_iff₀ (by positivity), sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hτ (mul_nonneg zero_le_two (tau_nonneg n))

theorem light_bound (a : Frame) (F : ℕ → ℕ → ℝ) (hF : a.Light F) (n : ℕ) (hn : 0 < n) :
    |a.light F n| ≤ (a.K : ℝ)^2 * tau n^2 := by
  let T := (Icc 1 a.U ×ˢ Icc 1 a.U).filter fun p => p.1 * p.2 ∣ n
  have hs : T ⊆ n.divisors ×ˢ n.divisors := by
    intro p hp
    have h := (mem_filter.mp hp).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right ..).trans h, hn.ne'⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left ..).trans h, hn.ne'⟩⟩
  rw [light, ← sum_product', ← sum_filter]
  calc
    _ ≤ ∑ _p ∈ T, (a.K : ℝ)^2 := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p hp => ?_)
      obtain ⟨hd, he⟩ := mem_product.mp (mem_filter.mp hp).1
      exact hF _ hd _ he
    _ ≤ ∑ _p ∈ n.divisors ×ˢ n.divisors, (a.K : ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, ← sq, tau, mul_comm]

end E821.Frame
