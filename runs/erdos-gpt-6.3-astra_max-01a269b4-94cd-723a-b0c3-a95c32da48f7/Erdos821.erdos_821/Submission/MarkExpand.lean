import Submission.Mark

/-! Products of marked primes, the factorial marker expansion, and its truncation error. -/
namespace E821.Band
open Finset
variable (b : Band)

lemma cardP_dvd (S : Finset b.Pr) (n : ℕ) : b.cardP S ∣ n ↔ S ⊆ b.marks n := by
  constructor
  · intro h p hp
    exact (b.marks_mem n p).mpr ((dvd_prod_of_mem (fun q : b.Pr => q.val) hp).trans h)
  · intro h
    unfold cardP
    refine prod_dvd_of_isRelPrime ?_ fun p hp => (b.marks_mem n p).mp (h hp)
    intro p _ q _ hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (b.pr p) (b.pr q)).mpr
      fun he => hpq (Subtype.ext he))

lemma cardP_injective : Function.Injective b.cardP := by
  suffices Function.LeftInverse b.marks b.cardP from this.injective
  intro S
  ext p
  rw [b.marks_mem, cardP, (b.pr p).prime.dvd_finsetProd_iff]
  simp [fun q : b.Pr => Nat.prime_dvd_prime_iff_eq (b.pr p) (b.pr q)]

private lemma abs_score (i r : ℕ) :
    |b.score i r| = (r.descFactorial i : ℝ) / b.L^i * (2^(r-i))⁻¹ := by
  have := b.Lpos
  rw [score, abs_mul, abs_of_nonneg (by positivity), abs_pow,
    show |(-1/2 : ℝ)| = 2⁻¹ by norm_num, inv_pow]

lemma score_bound (i r : ℕ) : |b.score i r| ≤ (i.factorial:ℝ) * 2^i / b.L^i := by
  rw [b.abs_score, ← div_eq_mul_inv, div_right_comm]
  apply div_le_div_of_nonneg_right _ (pow_nonneg b.Lpos.le _)
  rw [div_le_iff₀ (by positivity), mul_assoc, ← pow_add,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact_mod_cast (Nat.choose_le_two_pow r i).trans
    (Nat.pow_le_pow_right (by decide) (show r ≤ i + (r-i) by omega))

lemma mark_bound (i n : ℕ) : b.mark i n ≤ (i.factorial:ℝ) * 2^i / b.L^i := by
  rw [mark, ← b.abs_score]
  exact b.score_bound _ _

lemma mark_nn (i n : ℕ) : 0 ≤ b.mark i n := by
  rw [mark, ← b.abs_score]
  exact abs_nonneg _

/-- Once the `i` distinguished elements are fixed, the remaining choices contribute
`(1 - 1/2)^(z-i)` by the binomial theorem. -/
private lemma score_binomial (i z : ℕ) :
    ∑ r ∈ range (z + 1), (z.choose r : ℝ) * b.score i r =
      (z.descFactorial i : ℝ) / b.L^i * (2^(z-i))⁻¹ := by
  have hz (m : ℕ) (hm : m ≤ i) :
      ∑ r ∈ range m, (z.choose r : ℝ) * b.score i r = 0 := by
    refine sum_eq_zero fun r hr => ?_
    have hri := (mem_range.mp hr).trans_le hm
    simp [score, Nat.descFactorial_eq_zero_iff_lt.mpr hri]
  rcases lt_or_ge z i with h | h
  · rw [hz _ h]
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
  rw [show z + 1 = i + (z - i + 1) by omega, sum_range_add, hz _ le_rfl, zero_add,
    ← inv_pow, show (2:ℝ)⁻¹ = -1/2 + 1 by norm_num, add_pow, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hc : z.choose (i+j) * (i+j).descFactorial i = z.descFactorial i * (z-i).choose j := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      mul_left_comm, Nat.choose_mul (Nat.le_add_right i j), Nat.add_sub_cancel_left, mul_assoc]
  rw [score, Nat.add_sub_cancel_left, one_pow, mul_one, ← mul_assoc, ← mul_div_assoc,
    ← Nat.cast_mul, hc, Nat.cast_mul]
  ring

theorem mark_sum (i n : ℕ) : b.mark i n = ∑ S ∈ (b.marks n).powerset, b.score i S.card := by
  rw [mark, sum_powerset]
  simp only [sum_powersetCard, nsmul_eq_mul]
  exact (b.score_binomial i _).symm

theorem mark_error (i t n : ℕ) (hn : 0 < n) :
    |b.mark i n - b.approx i t n| ≤ (i.factorial:ℝ) * 2^i / b.L^i * tau n ^ 2 / 2^t := by
  let P := (b.marks n).powerset
  let Q := (b.small t).filter (fun S => b.cardP S ∣ n)
  have hQP : Q ⊆ P := fun S hS =>
    mem_powerset.mpr ((b.cardP_dvd S n).mp (mem_filter.mp hS).2)
  -- Distinct subsets give distinct divisors of n.
  have hP : (P.card : ℝ) ≤ tau n := by
    unfold tau
    rw [Nat.cast_le]
    refine card_le_card_of_injOn b.cardP ?_ b.cardP_injective.injOn
    intro S hS
    exact Nat.mem_divisors.mpr ⟨(b.cardP_dvd S n).mpr (mem_powerset.mp hS), hn.ne'⟩
  let C := (i.factorial:ℝ) * 2^i / b.L^i
  have hC : 0 ≤ C := by have := b.Lpos; positivity
  rw [b.mark_sum, approx, ← sum_filter, ← sum_sdiff_eq_sub hQP]
  change |∑ S ∈ P \ Q, b.score i S.card| ≤ C * tau n ^ 2 / 2^t
  by_cases h : (b.marks n).card ≤ t
  · have hPQ : P ⊆ Q := by
      intro S hS
      have hs := mem_powerset.mp hS
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (card_le_card hs).trans h⟩,
        (b.cardP_dvd S n).mpr hs⟩
    rw [sdiff_eq_empty_iff_subset.mpr hPQ, sum_empty, abs_zero]
    positivity
  have ht : (2 : ℝ)^t ≤ tau n := by
    refine le_trans ?_ hP
    simp only [P, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (le_of_not_ge h)
  have hcard : ((P \ Q).card : ℝ) ≤ tau n :=
    le_trans (Nat.cast_le.mpr (card_le_card sdiff_subset)) hP
  calc
    _ ≤ ∑ S ∈ P \ Q, |b.score i S.card| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ P \ Q, C := sum_le_sum fun S _ => b.score_bound i S.card
    _ = C * ((P \ Q).card:ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ C * tau n := mul_le_mul_of_nonneg_left hcard hC
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity), sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left ht (mul_nonneg hC (tau_nonneg _))

end E821.Band
