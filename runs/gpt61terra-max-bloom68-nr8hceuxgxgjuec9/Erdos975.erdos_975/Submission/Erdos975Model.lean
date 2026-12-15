import Submission.Erdos975Pairing
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Exact arithmetic used by the non-polynomial oscillating model. -/

open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Erdos975Model

theorem coprime_of_lt_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hlt : n < p) :
    n.Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have h := Nat.le_of_dvd hn hd
  omega

/-- Multiplication by primes greater than n introduces no new divisors below n. -/
theorem small_large_primes {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hnp : n < p) (hnq : n < q) :
    ((n * (p * q)).divisors.filter (fun d ↦ d ≤ n)) = n.divisors := by
  have hpos : 0 < n * (p * q) := Nat.mul_pos hn (Nat.mul_pos hp.pos hq.pos)
  ext d
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hd, hdn⟩
    have hdpos := Nat.pos_of_mem_divisors hd
    have hdp : d.Coprime p := coprime_of_lt_prime hdpos hp (by omega)
    have hdq : d.Coprime q := coprime_of_lt_prime hdpos hq (by omega)
    have hdvd : d ∣ n * (p * q) := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_divisors.mpr ⟨(hdp.mul_right hdq).dvd_of_dvd_mul_right hdvd,
      ne_of_gt hn⟩
  · intro hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    exact ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hdvd (p * q), ne_of_gt hpos⟩,
      Nat.le_of_dvd hn hdvd⟩

/-- When the two large primes agree, the total divisor count triples. -/
theorem count_square {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hnp : n < p) :
    (n * (p * p)).divisors.card = 3 * n.divisors.card := by
  have hcop : n.Coprime (p ^ 2) := (coprime_of_lt_prime hn hp hnp).pow_right 2
  have hcard : (p ^ 2).divisors.card = 3 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  have h := Nat.Coprime.card_divisors_mul hcop
  rw [hcard] at h
  simpa [pow_two, Nat.mul_comm] using h

/-- When the two large primes are distinct, the total divisor count quadruples. -/
theorem count_distinct {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hnp : n < p) (hnq : n < q) (hpq : p ≠ q) :
    (n * (p * q)).divisors.card = 4 * n.divisors.card := by
  have hnp := coprime_of_lt_prime hn hp hnp
  have hnq := coprime_of_lt_prime hn hq hnq
  have hpqcop : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have hcp : p.divisors.card = 2 := by
    have h := ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp
    simpa [ArithmeticFunction.sigma_zero_apply] using h
  have hcq : q.divisors.card = 2 := by
    have h := ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hq
    simpa [ArithmeticFunction.sigma_zero_apply] using h
  rw [Nat.Coprime.card_divisors_mul (hnp.mul_right hnq),
    Nat.Coprime.card_divisors_mul hpqcop, hcp, hcq]
  omega

/-- The paired middle range has exactly one copy of the divisors of n. -/
theorem middle_square {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hnp : n < p) :
    (((n * (p * p)).divisors.filter
      (fun d ↦ n < d ∧ n < (n * (p * p)) / d))).card = n.divisors.card := by
  have hlt : n < p * p := by
    have := hp.two_le
    nlinarith
  have hgt : n * n < n * (p * p) := Nat.mul_lt_mul_of_pos_left hlt hn
  have h := Erdos975Pairing.divisor_pair_partition (n * (p * p)) n hgt
  rw [small_large_primes hn hp hp hnp hnp, count_square hn hp hnp] at h
  omega

/-- The paired middle range has exactly two copies when the primes differ. -/
theorem middle_distinct {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hnp : n < p) (hnq : n < q) (hpq : p ≠ q) :
    (((n * (p * q)).divisors.filter
      (fun d ↦ n < d ∧ n < (n * (p * q)) / d))).card = 2 * n.divisors.card := by
  have hlt : n < p * q := by
    have := hq.two_le
    nlinarith
  have hgt : n * n < n * (p * q) := Nat.mul_lt_mul_of_pos_left hlt hn
  have h := Erdos975Pairing.divisor_pair_partition (n * (p * q)) n hgt
  rw [small_large_primes hn hp hq hnp hnq, count_distinct hn hp hq hnp hnq hpq] at h
  omega

/- The same construction can be shifted so every value is coprime to its index. -/

theorem shifted_coprime (n p q : ℕ) (hn : 0 < n)
    (hp : p.Prime) (hq : q.Prime) (hnp : n < p) (hnq : n < q) :
    n.Coprime ((n + 1) * (p * q)) := by
  have hn1 : n.Coprime (n + 1) := by
    rw [add_comm n 1, Nat.coprime_add_self_right]
    exact Nat.coprime_one_right n
  exact hn1.mul_right ((coprime_of_lt_prime hn hp hnp).mul_right
    (coprime_of_lt_prime hn hq hnq))

theorem shifted_small (n p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hnp : n + 1 < p) (hnq : n + 1 < q) :
    (((n + 1) * (p * q)).divisors.filter (fun d ↦ d ≤ n)).card + 1 =
      (n + 1).divisors.card := by
  have hsmall := small_large_primes (show 0 < n + 1 by omega) hp hq hnp hnq
  have hfilter : ((n + 1) * (p * q)).divisors.filter (fun d ↦ d ≤ n) =
      (n + 1).divisors.erase (n + 1) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hd, hdn⟩
      have hdm : d ∈ ((n + 1) * (p * q)).divisors.filter (fun d ↦ d ≤ n + 1) :=
        Finset.mem_filter.mpr ⟨hd, by omega⟩
      rw [hsmall] at hdm
      exact ⟨by omega, hdm⟩
    · rintro ⟨hne, hd⟩
      have hdvd : d ∣ n + 1 := (Nat.mem_divisors.mp hd).1
      have hle : d ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
      have hdm : d ∈ ((n + 1) * (p * q)).divisors.filter (fun d ↦ d ≤ n + 1) := by
        rw [hsmall]
        exact hd
      exact ⟨(Finset.mem_filter.mp hdm).1, by omega⟩
  rw [hfilter]
  exact Finset.card_erase_add_one (Nat.mem_divisors_self (n + 1) (by omega))

theorem shifted_square_middle (n p : ℕ) (hp : p.Prime) (hnp : n + 1 < p) :
    (((n + 1) * (p * p)).divisors.filter
      (fun d ↦ n < d ∧ n < ((n + 1) * (p * p)) / d)).card =
      (n + 1).divisors.card + 2 := by
  have hgt : n * n < (n + 1) * (p * p) := by
    have hp2 := hp.two_le
    nlinarith
  have h := Erdos975Pairing.divisor_pair_partition ((n + 1) * (p * p)) n hgt
  have hs := shifted_small n p p hp hp hnp hnp
  have ht := count_square (show 0 < n + 1 by omega) hp hnp
  omega

theorem shifted_distinct_middle (n p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hnp : n + 1 < p) (hnq : n + 1 < q) (hpq : p ≠ q) :
    (((n + 1) * (p * q)).divisors.filter
      (fun d ↦ n < d ∧ n < ((n + 1) * (p * q)) / d)).card =
      2 * (n + 1).divisors.card + 2 := by
  have hgt : n * n < (n + 1) * (p * q) := by
    have hq2 := hq.two_le
    have hpqge : p ≤ p * q := by nlinarith
    have hprod : n + 1 < p * q := lt_of_lt_of_le hnp hpqge
    have hmult := Nat.mul_lt_mul_of_pos_left hprod (by omega : 0 < n + 1)
    nlinarith
  have h := Erdos975Pairing.divisor_pair_partition ((n + 1) * (p * q)) n hgt
  have hs := shifted_small n p q hp hq hnp hnq
  have ht := count_distinct (show 0 < n + 1 by omega) hp hq hnp hnq hpq
  omega

/-- One step of deterministic weighted rounding, used to arrange an oscillating
selected contribution without changing the small-divisor terms. -/
theorem greedy_round_step (selected target increment weight bound : ℝ)
    (hi : 0 ≤ increment) (hw : 0 ≤ weight) (hw1 : weight ≤ 1)
    (hl : target ≤ selected) (hu : selected - target ≤ bound) :
    let newSelected := selected + if selected < target + weight * increment then increment else 0
    let newTarget := target + weight * increment
    newTarget ≤ newSelected ∧ newSelected - newTarget ≤ max bound increment := by
  dsimp only
  by_cases h : selected < target + weight * increment
  · simp only [h, ↓reduceIte]
    have hm : increment ≤ max bound increment := le_max_right _ _
    constructor <;> nlinarith
  · simp only [h, ↓reduceIte]
    have hm : bound ≤ max bound increment := le_max_left _ _
    constructor <;> nlinarith


/-- Target weight after N terms in the deterministic rounding scheme. -/
def greedyTarget (a w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, w n * a n

/-- Running selected weight in the deterministic rounding scheme. -/
noncomputable def greedySelected (a w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | N + 1 => greedySelected a w N +
      if greedySelected a w N < greedyTarget a w (N + 1) then a N else 0

/-- The corresponding zero-one choice. -/
noncomputable def greedyBit (a w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if greedySelected a w n < greedyTarget a w (n + 1) then 1 else 0

/-- The recursive selected weight is the sum of the selected summands. -/
theorem greedySelected_eq_sum (a w : ℕ → ℝ) (N : ℕ) :
    greedySelected a w N = ∑ n ∈ Finset.range N, greedyBit a w n * a n := by
  induction N with
  | zero => simp [greedySelected]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [greedySelected, greedyBit]
    split_ifs <;> simp

/-- Weighted greedy rounding has an error at most the largest summand. -/
theorem greedy_round_error (a w : ℕ → ℝ) (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (ha : ∀ n < N, 0 ≤ a n ∧ a n ≤ B)
    (hw : ∀ n < N, 0 ≤ w n ∧ w n ≤ 1) :
    greedyTarget a w N ≤ greedySelected a w N ∧
      greedySelected a w N - greedyTarget a w N ≤ B := by
  induction N with
  | zero => simp [greedyTarget, greedySelected, hB]
  | succ N ih =>
    have hprev := ih (fun n hn ↦ ha n (by omega)) (fun n hn ↦ hw n (by omega))
    have hinc := ha N (by omega)
    have hwgt := hw N (by omega)
    have hstep := greedy_round_step (greedySelected a w N) (greedyTarget a w N)
      (a N) (w N) B hinc.1 hwgt.1 hwgt.2 hprev.1 hprev.2
    by_cases hcase : greedySelected a w N < greedyTarget a w N + w N * a N
    · simp [greedySelected, greedyTarget, Finset.sum_range_succ,
        max_eq_left hinc.2] at hstep ⊢
      exact hstep
    · simp [greedySelected, greedyTarget, Finset.sum_range_succ,
        max_eq_left hinc.2] at hstep ⊢
      exact hstep


/-- Each rounding choice is exactly zero or one. -/
theorem greedyBit_zero_or_one (a w : ℕ → ℝ) (n : ℕ) :
    greedyBit a w n = 0 ∨ greedyBit a w n = 1 := by
  dsimp [greedyBit]
  split_ifs <;> simp

/-- The finite weighted-sum discrepancy is nonnegative and at most `B`. -/
theorem greedy_round_sum_error (a w : ℕ → ℝ) (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (ha : ∀ n < N, 0 ≤ a n ∧ a n ≤ B)
    (hw : ∀ n < N, 0 ≤ w n ∧ w n ≤ 1) :
    0 ≤ (∑ n ∈ Finset.range N, greedyBit a w n * a n) -
        (∑ n ∈ Finset.range N, w n * a n) ∧
      (∑ n ∈ Finset.range N, greedyBit a w n * a n) -
        (∑ n ∈ Finset.range N, w n * a n) ≤ B := by
  have h := greedy_round_error a w N B hB ha hw
  rw [greedySelected_eq_sum, greedyTarget] at h
  constructor <;> linarith

#print axioms small_large_primes
#print axioms count_square
#print axioms count_distinct
#print axioms middle_square
#print axioms middle_distinct
#print axioms shifted_coprime
#print axioms shifted_small
#print axioms shifted_square_middle
#print axioms shifted_distinct_middle
#print axioms greedy_round_step
#print axioms greedySelected_eq_sum
#print axioms greedy_round_error
#print axioms greedyBit_zero_or_one
#print axioms greedy_round_sum_error
end Erdos975Model
