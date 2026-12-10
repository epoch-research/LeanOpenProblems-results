import Submission.ProgressionCounts
import Submission.DivisorSelection
import Submission.ReciprocalSums

/-!
# An upper bound for the large-Carmichael-function range

At the integer grid `X = A * B²`, Carmichael numbers with lambda greater than
`B³` contribute at most `4 * A * B`. The proof partitions them by a large
prime divisor, a small value of `n`, or a selected intermediate divisor.
-/

open scoped BigOperators

namespace Erdos1057.Auxiliary

/-- The contribution of Carmichael numbers with a prime divisor greater than `B`. -/
theorem ncard_carmichael_large_prime_le (N B : ℕ) (hB : 0 < B) :
    (Set.ncard {n : ℕ | IsCarmichael n ∧ n ≤ N ∧
      ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ n} : ℝ) ≤ (N : ℝ) / B := by
  classical
  let P := (Finset.Ioc B N).filter Nat.Prime
  have heq : {n : ℕ | IsCarmichael n ∧ n ≤ N ∧
      ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ n} =
      ⋃ p ∈ P, {n : ℕ | IsCarmichael n ∧ n ≤ N ∧ p ∣ n} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, P, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hn, hN, p, hp, hBp, hpn⟩
      have hn0 : 0 < n := lt_trans Nat.zero_lt_one (isCarmichael_iff_korselt.mp hn).1
      exact ⟨p, ⟨⟨hBp, (Nat.le_of_dvd hn0 hpn).trans hN⟩, hp⟩, hn, hN, hpn⟩
    · rintro ⟨p, ⟨⟨hBp, _⟩, hp⟩, hn, hN, hpn⟩
      exact ⟨hn, hN, p, hp, hBp, hpn⟩
  rw [heq]
  calc
    _ ≤ ∑ p ∈ P,
        (Set.ncard {n : ℕ | IsCarmichael n ∧ n ≤ N ∧ p ∣ n} : ℝ) := by
      exact_mod_cast P.set_ncard_biUnion_le
        (fun p ↦ {n : ℕ | IsCarmichael n ∧ n ≤ N ∧ p ∣ n})
    _ ≤ ∑ p ∈ P, (N : ℝ) / ((p : ℝ) * (p - 1 : ℕ)) := by
      apply Finset.sum_le_sum
      intro p hp
      exact ncard_carmichael_prime_dvd_le N p (Finset.mem_filter.mp hp).2
    _ ≤ ∑ p ∈ Finset.Ioc B N, (N : ℝ) / ((p : ℝ) * (p - 1 : ℕ)) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ by positivity)
    _ = (N : ℝ) * ∑ p ∈ Finset.Ioc B N, 1 / ((p : ℝ) * (p - 1 : ℕ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ (N : ℝ) * (1 / (B : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_Ioc_one_div_mul_pred_le B N hB) (Nat.cast_nonneg N)
    _ = (N : ℝ) / B := by ring

private lemma grid_fraction_le {A B d q : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 < d) (hq : 0 < q)
    (h : B * d ≤ A * q) :
    A * B ^ 2 / (d * q) ≤ A ^ 2 * B / d ^ 2 := by
  apply (div_le_div_iff₀ (mul_pos hd hq) (sq_pos_of_pos hd)).mpr
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ A * B * d by positivity)]

/-- The selected-divisor part of the grid estimate, without requiring that the
numbers being counted themselves be Carmichael. -/
theorem ncard_grid_divisors_le (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ A * B ^ 2 ∧
      ∃ d : ℕ, A < d ∧ d ≤ A * B ∧
        Nat.Coprime d (ArithmeticFunction.carmichael d) ∧
        B * d < A * ArithmeticFunction.carmichael d ∧
        d ∣ n ∧ ArithmeticFunction.carmichael d ∣ n - 1} : ℝ) ≤
      2 * (A : ℝ) * B := by
  classical
  let D := (Finset.Ioc A (A * B)).filter fun d ↦
    Nat.Coprime d (ArithmeticFunction.carmichael d) ∧
      B * d < A * ArithmeticFunction.carmichael d
  let S : ℕ → Set ℕ := fun d ↦ {n : ℕ | 1 ≤ n ∧ n ≤ A * B ^ 2 ∧
    d ∣ n ∧ ArithmeticFunction.carmichael d ∣ n - 1}
  have heq : {n : ℕ | 1 ≤ n ∧ n ≤ A * B ^ 2 ∧
      ∃ d : ℕ, A < d ∧ d ≤ A * B ∧
        Nat.Coprime d (ArithmeticFunction.carmichael d) ∧
        B * d < A * ArithmeticFunction.carmichael d ∧
        d ∣ n ∧ ArithmeticFunction.carmichael d ∣ n - 1} = ⋃ d ∈ D, S d := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, D, S, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hn, hN, d, hAd, hdAB, hc, hl, hd, hq⟩
      exact ⟨d, ⟨⟨hAd, hdAB⟩, hc, hl⟩, hn, hN, hd, hq⟩
    · rintro ⟨d, ⟨⟨hAd, hdAB⟩, hc, hl⟩, hn, hN, hd, hq⟩
      exact ⟨hn, hN, d, hAd, hdAB, hc, hl, hd, hq⟩
  rw [heq]
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  calc
    _ ≤ ∑ d ∈ D, ((S d).ncard : ℝ) := by
      exact_mod_cast D.set_ncard_biUnion_le S
    _ ≤ ∑ d ∈ D, (1 + (A : ℝ) ^ 2 * B / (d : ℝ) ^ 2) := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdI, hcop, hratio⟩ := Finset.mem_filter.mp hd
      have hd0 : 0 < d := hA.trans (Finset.mem_Ioc.mp hdI).1
      have hq0 : 0 < ArithmeticFunction.carmichael d := by
        by_contra hq
        have hq' : ArithmeticFunction.carmichael d = 0 := Nat.eq_zero_of_not_pos hq
        rw [hq', mul_zero] at hratio
        omega
      calc
        ((S d).ncard : ℝ) ≤ 1 + ((A * B ^ 2 : ℕ) : ℝ) /
            ((d : ℝ) * ArithmeticFunction.carmichael d) :=
          ncard_coprime_progression_le (A * B ^ 2) d
            (ArithmeticFunction.carmichael d) hd0 hq0 hcop
        _ ≤ 1 + (A : ℝ) ^ 2 * B / (d : ℝ) ^ 2 := by
          push_cast
          apply add_le_add_right
          exact grid_fraction_le hAr.le hBr.le (by exact_mod_cast hd0)
            (by exact_mod_cast hq0) (by exact_mod_cast hratio.le)
    _ ≤ ∑ d ∈ Finset.Ioc A (A * B), (1 + (A : ℝ) ^ 2 * B / (d : ℝ) ^ 2) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ by positivity)
    _ = ((Finset.Ioc A (A * B)).card : ℝ) +
        (A : ℝ) ^ 2 * B * ∑ d ∈ Finset.Ioc A (A * B), 1 / (d : ℝ) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · simp
      · apply Finset.sum_congr rfl
        intro d _
        ring
    _ ≤ (A : ℝ) * B + (A : ℝ) ^ 2 * B * (1 / (A : ℝ)) := by
      exact add_le_add (card_Ioc_mul_le A B)
        (mul_le_mul_of_nonneg_left (sum_Ioc_one_div_sq_le A (A * B) hA) (by positivity))
    _ = 2 * (A : ℝ) * B := by
      field_simp
      ring

/-- A uniform finite bound for the portion with large canonical lambda value. -/
theorem large_lambda_count_grid_le (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    (Set.ncard {n : ℕ | IsCarmichael n ∧ n ≤ A * B ^ 2 ∧
      B ^ 3 < ArithmeticFunction.carmichael n} : ℝ) ≤ 4 * (A : ℝ) * B := by
  classical
  let L : Set ℕ := {n | IsCarmichael n ∧ n ≤ A * B ^ 2 ∧
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ n}
  let R : Set ℕ := {n | 1 ≤ n ∧ n ≤ A * B ^ 2 ∧
    ∃ d : ℕ, A < d ∧ d ≤ A * B ∧
      Nat.Coprime d (ArithmeticFunction.carmichael d) ∧
      B * d < A * ArithmeticFunction.carmichael d ∧
      d ∣ n ∧ ArithmeticFunction.carmichael d ∣ n - 1}
  have hsub : {n : ℕ | IsCarmichael n ∧ n ≤ A * B ^ 2 ∧
      B ^ 3 < ArithmeticFunction.carmichael n} ⊆ L ∪ (Set.Icc 1 A ∪ R) := by
    intro n hn
    have hn1 : 1 ≤ n := (isCarmichael_iff_korselt.mp hn.1).1.le
    by_cases hlarge : ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ n
    · exact Or.inl ⟨hn.1, hn.2.1, hlarge⟩
    by_cases hnA : n ≤ A
    · exact Or.inr (Or.inl ⟨hn1, hnA⟩)
    have hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B := by
      intro p hp hpn
      by_contra h
      exact hlarge ⟨p, hp, Nat.lt_of_not_ge h, hpn⟩
    obtain ⟨d, hd, hAd, hdAB, hc, hq, hl⟩ :=
      exists_divisor_of_large_lambda hA hB hn.1 hn.2.1 hn.2.2
        (Nat.lt_of_not_ge hnA) hprime
    exact Or.inr (Or.inr ⟨hn1, hn.2.1, d, hAd, hdAB, hc, hl, hd, hq⟩)
  have hLfin : L.Finite := (Set.finite_Iic (A * B ^ 2)).subset (by
    intro n hn
    exact hn.2.1)
  have hRfin : R.Finite := (Set.finite_Iic (A * B ^ 2)).subset (by
    intro n hn
    exact hn.2.1)
  have hcount : (Set.ncard {n : ℕ | IsCarmichael n ∧ n ≤ A * B ^ 2 ∧
      B ^ 3 < ArithmeticFunction.carmichael n} : ℝ) ≤
      (L.ncard : ℝ) + (A : ℝ) + (R.ncard : ℝ) := by
    have hc := (Set.ncard_le_ncard hsub
      (hLfin.union ((Set.finite_Icc 1 A).union hRfin))).trans
      ((Set.ncard_union_le L (Set.Icc 1 A ∪ R)).trans
        (Nat.add_le_add_left (Set.ncard_union_le (Set.Icc 1 A) R) L.ncard))
    simp only [Set.ncard_Icc_nat, Nat.add_sub_cancel] at hc
    exact_mod_cast (by simpa only [add_assoc] using hc)
  have hLb : (L.ncard : ℝ) ≤ (A : ℝ) * B := by
    calc
      (L.ncard : ℝ) ≤ ((A * B ^ 2 : ℕ) : ℝ) / B :=
        ncard_carmichael_large_prime_le (A * B ^ 2) B hB
      _ = (A : ℝ) * B := by
        push_cast
        have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
        field_simp
  have hRb : (R.ncard : ℝ) ≤ 2 * (A : ℝ) * B := ncard_grid_divisors_le A B hA hB
  have hAle : (A : ℝ) ≤ (A : ℝ) * B := by
    exact_mod_cast Nat.le_mul_of_pos_right A hB
  linarith

end Erdos1057.Auxiliary
