import FormalConjecturesUtil

/-!
# Exact divisor partition at a cutoff below the square root

This file is independent of `Submission/Spec.lean`.

For `N ^ 2 < m`, the divisors of `m` split into small divisors `d ≤ N`,
strict middle divisors `N < d ∧ N * d < m`, and large divisors `m ≤ N * d`.
The complement map `d ↦ m / d` exchanges the small and large sets.
The product inequalities are intentional: they remain meaningful at `N = 0`
and avoid any ambiguity about real division versus natural floor division.
-/

set_option autoImplicit false

namespace DivisorPartition975

/-- Divisors at or below the cutoff. -/
def smallDivisors (m N : ℕ) : Finset ℕ :=
  m.divisors.filter (fun d => d ≤ N)

/-- Divisors strictly between the cutoff and its complementary threshold. -/
def middleDivisors (m N : ℕ) : Finset ℕ :=
  m.divisors.filter (fun d => N < d ∧ N * d < m)

/-- Divisors at or above the complementary threshold, including equality. -/
def largeDivisors (m N : ℕ) : Finset ℕ :=
  m.divisors.filter (fun d => m ≤ N * d)

/-- The complementary factor is again a divisor. -/
lemma complement_mem_divisors {m d : ℕ} (hd : d ∈ m.divisors) :
    m / d ∈ m.divisors :=
  Nat.mem_divisors.mpr
    ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), Nat.ne_zero_of_mem_divisors hd⟩

/-- Complementation is an involution on the divisor finset. -/
lemma complement_complement {m d : ℕ} (hd : d ∈ m.divisors) :
    m / (m / d) = d :=
  Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (Nat.ne_zero_of_mem_divisors hd)

/-- Exact division by a divisor converts the large inequality to a small complement.
No positivity assumption on the cutoff is needed. -/
lemma complement_mem_small_iff {m N d : ℕ} (hd : d ∈ m.divisors) :
    m / d ∈ smallDivisors m N ↔ d ∈ largeDivisors m N := by
  simp only [smallDivisors, largeDivisors, Finset.mem_filter, hd,
    complement_mem_divisors hd, true_and]
  exact Nat.div_le_iff_le_mul_of_dvd
    (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)) (Nat.dvd_of_mem_divisors hd)

/-- Complementation also sends small divisors to large divisors. -/
lemma complement_mem_large_iff {m N d : ℕ} (hd : d ∈ m.divisors) :
    m / d ∈ largeDivisors m N ↔ d ∈ smallDivisors m N := by
  have h := complement_mem_small_iff (N := N) (complement_mem_divisors hd)
  simpa only [complement_complement hd] using h.symm

/-- An explicit equivalence, with `d ↦ m / d` in both directions.
It is valid even for `N = 0` and for the empty divisor finset at `m = 0`. -/
def smallLargeEquiv (m N : ℕ) :
    {d // d ∈ smallDivisors m N} ≃ {d // d ∈ largeDivisors m N} where
  toFun d := ⟨m / d.1,
    (complement_mem_large_iff (Finset.mem_filter.mp d.2).1).mpr d.2⟩
  invFun d := ⟨m / d.1,
    (complement_mem_small_iff (Finset.mem_filter.mp d.2).1).mpr d.2⟩
  left_inv d := Subtype.ext (complement_complement (Finset.mem_filter.mp d.2).1)
  right_inv d := Subtype.ext (complement_complement (Finset.mem_filter.mp d.2).1)

/-- Small and large divisor counts are equal, for every natural cutoff. -/
theorem card_small_eq_card_large (m N : ℕ) :
    (smallDivisors m N).card = (largeDivisors m N).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (smallLargeEquiv m N)

@[simp]
lemma smallDivisors_zero_cutoff (m : ℕ) : smallDivisors m 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  have hpos := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
  have hle := (Finset.mem_filter.mp hd).2
  omega

@[simp]
lemma largeDivisors_zero_cutoff (m : ℕ) : largeDivisors m 0 = ∅ := by
  by_cases hm : m = 0 <;> simp [largeDivisors, hm]

@[simp]
lemma middleDivisors_zero_cutoff (m : ℕ) : middleDivisors m 0 = m.divisors := by
  ext d
  simp only [middleDivisors, Finset.mem_filter, zero_mul]
  constructor
  · exact fun hd => hd.1
  · intro hd
    exact ⟨hd, Nat.pos_of_mem_divisors hd,
      Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd)⟩

/-- The square-root hypothesis puts every small divisor strictly below the
large threshold. This arithmetic lemma does not require divisibility. -/
lemma mul_lt_of_le_cutoff {m N d : ℕ} (h : N ^ 2 < m) (hd : d ≤ N) :
    N * d < m := by
  exact (Nat.mul_le_mul_left N hd).trans_lt (by simpa only [pow_two] using h)

/-- Under the square-root hypothesis a large divisor is above the cutoff. -/
lemma cutoff_lt_of_large {m N d : ℕ} (h : N ^ 2 < m) (hd : m ≤ N * d) :
    N < d := by
  by_contra hnot
  exact (not_le_of_gt (mul_lt_of_le_cutoff h (Nat.le_of_not_gt hnot))) hd

/-- Small and large divisors do not overlap under the square-root hypothesis. -/
theorem small_large_disjoint {m N : ℕ} (h : N ^ 2 < m) :
    Disjoint (smallDivisors m N) (largeDivisors m N) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hs hl
  exact (not_le_of_gt (mul_lt_of_le_cutoff h (Finset.mem_filter.mp hs).2))
    (Finset.mem_filter.mp hl).2

/-- The three-way count, including the complementary boundary in the large set. -/
theorem card_divisors_partition {m N : ℕ} (h : N ^ 2 < m) :
    m.divisors.card = (smallDivisors m N).card +
      (middleDivisors m N).card + (largeDivisors m N).card := by
  have hsmall : (smallDivisors m N).card +
      (m.divisors.filter (fun d => N < d)).card = m.divisors.card := by
    simpa only [smallDivisors, not_le] using
      (Finset.card_filter_add_card_filter_not (s := m.divisors) (fun d : ℕ => d ≤ N))
  have hlarge :
      (m.divisors.filter (fun d => N < d)).filter (fun d => ¬ N * d < m) =
        largeDivisors m N := by
    ext d
    simp only [largeDivisors, Finset.mem_filter, not_lt]
    constructor
    · exact fun hd => ⟨hd.1.1, hd.2⟩
    · exact fun hd => ⟨⟨hd.1, cutoff_lt_of_large h hd.2⟩, hd.2⟩
  have hmiddle :
      (m.divisors.filter (fun d => N < d)).filter (fun d => N * d < m) =
        middleDivisors m N := by
    simp only [middleDivisors, Finset.filter_filter]
  have hrest := Finset.card_filter_add_card_filter_not
    (s := m.divisors.filter (fun d => N < d)) (fun d : ℕ => N * d < m)
  rw [hlarge, hmiddle] at hrest
  omega

/-- The exact requested decomposition. In particular, there is no hypothesis `0 < N`. -/
theorem card_divisors_decomposition {m N : ℕ} (h : N ^ 2 < m) :
    m.divisors.card =
      2 * (m.divisors.filter (fun d => d ≤ N)).card +
        (m.divisors.filter (fun d => N < d ∧ N * d < m)).card := by
  have hpart := card_divisors_partition h
  have hpair := card_small_eq_card_large m N
  change m.divisors.card = 2 * (smallDivisors m N).card + (middleDivisors m N).card
  omega

/- ## Quotient formulations, with the endpoints and positivity hypotheses explicit -/

/-- The middle condition says that both members of a complementary pair are
strictly above the cutoff. This formulation is valid also at `N = 0`. -/
theorem middleDivisors_eq_filter_complement (m N : ℕ) :
    middleDivisors m N = m.divisors.filter (fun d => N < d ∧ N < m / d) := by
  unfold middleDivisors
  apply Finset.filter_congr
  intro d hd
  rw [Nat.lt_div_iff_mul_lt_of_dvd
    (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)) (Nat.dvd_of_mem_divisors hd)]

/-- With a positive cutoff, the strict product bound is exactly a strict real
quotient bound. -/
lemma mul_lt_iff_lt_real_div {m N d : ℕ} (hN : 0 < N) :
    N * d < m ↔ (d : ℝ) < (m : ℝ) / (N : ℝ) := by
  rw [lt_div_iff₀ (show (0 : ℝ) < N by exact_mod_cast hN)]
  norm_cast
  rw [Nat.mul_comm]

/-- The complementary real endpoint is closed, not open. -/
lemma le_mul_iff_real_div_le {m N d : ℕ} (hN : 0 < N) :
    m ≤ N * d ↔ (m : ℝ) / (N : ℝ) ≤ (d : ℝ) := by
  rw [div_le_iff₀ (show (0 : ℝ) < N by exact_mod_cast hN)]
  norm_cast
  rw [Nat.mul_comm]

/-- The middle set is the open real interval `(N, m / N)` restricted to divisors. -/
theorem middleDivisors_eq_filter_real {m N : ℕ} (hN : 0 < N) :
    middleDivisors m N =
      m.divisors.filter (fun d : ℕ => (N : ℝ) < (d : ℝ) ∧ (d : ℝ) < (m : ℝ) / N) := by
  unfold middleDivisors
  apply Finset.filter_congr
  intro d _
  rw [Nat.cast_lt, ← mul_lt_iff_lt_real_div hN]

/-- The large set includes divisors at the real endpoint `m / N`. -/
theorem largeDivisors_eq_filter_real {m N : ℕ} (hN : 0 < N) :
    largeDivisors m N =
      m.divisors.filter (fun d : ℕ => (m : ℝ) / (N : ℝ) ≤ (d : ℝ)) := by
  unfold largeDivisors
  apply Finset.filter_congr
  intro d _
  exact le_mul_iff_real_div_le hN

/-- For arbitrary naturals, the always-correct floor-division endpoint is
`d ≤ (m - 1) / N`, assuming `m > 0` and `N > 0`. -/
lemma mul_lt_iff_le_pred_div {m N d : ℕ} (hm : 0 < m) (hN : 0 < N) :
    N * d < m ↔ d ≤ (m - 1) / N := by
  rw [Nat.le_div_iff_mul_le hN, Nat.mul_comm d N]
  omega

/-- A natural floor-division formulation with a non-strict upper endpoint. -/
theorem middleDivisors_eq_filter_pred_div {m N : ℕ} (hm : 0 < m) (hN : 0 < N) :
    middleDivisors m N =
      m.divisors.filter (fun d => N < d ∧ d ≤ (m - 1) / N) := by
  unfold middleDivisors
  apply Finset.filter_congr
  intro d _
  rw [← mul_lt_iff_le_pred_div hm hN]

/-- A strict natural-quotient endpoint is also valid *on divisors above the
cutoff*. The extra divisibility and lower-bound hypotheses justify this; it is
not obtained by simply replacing real division with natural division. -/
lemma mul_lt_iff_lt_nat_div_of_mem {m N d : ℕ} (hd : d ∈ m.divisors)
    (hN : 0 < N) (hNd : N < d) :
    N * d < m ↔ d < m / N := by
  have hdvd := Nat.dvd_of_mem_divisors hd
  constructor
  · intro hmul
    have hcomp : N < m / d :=
      (Nat.lt_div_iff_mul_lt_of_dvd (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))
        hdvd).mpr hmul
    have hprod := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hcomp)
    rw [Nat.div_mul_cancel hdvd] at hprod
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le hN).mpr
    nlinarith
  · intro hdiv
    have hprod := (Nat.le_div_iff_mul_le hN).mp (Nat.succ_le_of_lt hdiv)
    nlinarith

/-- In this restricted divisor middle set, the open natural-quotient interval
agrees with the open real-quotient interval when the cutoff is positive. -/
theorem middleDivisors_eq_filter_nat_div {m N : ℕ} (hN : 0 < N) :
    middleDivisors m N = m.divisors.filter (fun d => N < d ∧ d < m / N) := by
  unfold middleDivisors
  apply Finset.filter_congr
  intro d hd
  by_cases hNd : N < d
  · simp only [hNd, true_and]
    exact mul_lt_iff_lt_nat_div_of_mem hd hN hNd
  · simp only [hNd, false_and]

/- ## Real-valued pointwise and finite-sum formulas -/

/-- The pointwise count as an equality of real numbers; valid also at cutoff zero. -/
theorem card_divisors_decomposition_real {m N : ℕ} (h : N ^ 2 < m) :
    (m.divisors.card : ℝ) =
      2 * ((m.divisors.filter (fun d => d ≤ N)).card : ℝ) +
        ((m.divisors.filter (fun d => N < d ∧ N * d < m)).card : ℝ) := by
  exact_mod_cast card_divisors_decomposition h

/-- The real-valued pointwise formula with its middle interval written using
real division. Unlike the product formulation, this requires `0 < N`. -/
theorem card_divisors_decomposition_real_interval {m N : ℕ}
    (hN : 0 < N) (h : N ^ 2 < m) :
    (m.divisors.card : ℝ) =
      2 * ((m.divisors.filter (fun d => d ≤ N)).card : ℝ) +
        ((m.divisors.filter
          (fun d : ℕ => (N : ℝ) < (d : ℝ) ∧ (d : ℝ) < (m : ℝ) / N)).card : ℝ) := by
  have hreal := card_divisors_decomposition_real h
  change (m.divisors.card : ℝ) =
    2 * ((smallDivisors m N).card : ℝ) + ((middleDivisors m N).card : ℝ) at hreal
  rw [middleDivisors_eq_filter_real hN] at hreal
  exact hreal

/-- Sum the pointwise identity over any finite set of indices on which
`n ^ 2 < m n`. All sums and multiplications in this statement are real-valued. -/
theorem sum_card_divisors_decomposition (m : ℕ → ℕ) (s : Finset ℕ)
    (h : ∀ n ∈ s, n ^ 2 < m n) :
    (∑ n ∈ s, ((m n).divisors.card : ℝ)) =
      2 * (∑ n ∈ s, ((smallDivisors (m n) n).card : ℝ)) +
        ∑ n ∈ s, ((middleDivisors (m n) n).card : ℝ) := by
  calc
    (∑ n ∈ s, ((m n).divisors.card : ℝ)) =
        ∑ n ∈ s, (2 * ((smallDivisors (m n) n).card : ℝ) +
          ((middleDivisors (m n) n).card : ℝ)) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact card_divisors_decomposition_real (h n hn)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- A tail-sum version for any sequence satisfying the square-root hypothesis
after a fixed cutoff. It is valid for every upper bound, including empty intervals. -/
theorem sum_Icc_card_divisors_decomposition (m : ℕ → ℕ) (K X : ℕ)
    (h : ∀ n, K ≤ n → n ^ 2 < m n) :
    (∑ n ∈ Finset.Icc K X, ((m n).divisors.card : ℝ)) =
      2 * (∑ n ∈ Finset.Icc K X, ((smallDivisors (m n) n).card : ℝ)) +
        ∑ n ∈ Finset.Icc K X, ((middleDivisors (m n) n).card : ℝ) := by
  exact sum_card_divisors_decomposition m _
    (fun n hn => h n (Finset.mem_Icc.mp hn).1)

open scoped ArithmeticFunction.sigma

/-- The same real tail-sum identity in divisor-counting-function notation, with
a real upper bound and its natural floor, as in the problem's summation convention. -/
theorem sum_Icc_floor_sigma_zero_decomposition (m : ℕ → ℕ) (K : ℕ) (x : ℝ)
    (h : ∀ n, K ≤ n → n ^ 2 < m n) :
    (∑ n ∈ Finset.Icc K ⌊x⌋₊, (σ 0 (m n) : ℝ)) =
      2 * (∑ n ∈ Finset.Icc K ⌊x⌋₊, ((smallDivisors (m n) n).card : ℝ)) +
        ∑ n ∈ Finset.Icc K ⌊x⌋₊, ((middleDivisors (m n) n).card : ℝ) := by
  simpa only [ArithmeticFunction.sigma_zero_apply] using
    sum_Icc_card_divisors_decomposition m K ⌊x⌋₊ h

end DivisorPartition975
