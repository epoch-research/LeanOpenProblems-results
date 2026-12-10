import FormalConjecturesUtil
import Submission.RealVariable

/-!
# Small, paired, and middle divisors

If `N * N < m`, the divisors of `m` split into the small divisors `d ≤ N`,
their complementary divisors `m / d ≤ N`, and the middle divisors for which
both `N < d` and `N < m / d`. Complementation is an involution, so the first
two parts have the same cardinality. The symmetric middle condition avoids
replacing an exact divisibility condition with a strict quotient boundary.
-/

open Filter
open scoped Topology

namespace Erdos975

/-- Complementation preserves the divisor finset. -/
lemma divisor_complement_mem {m d : ℕ} (hd : d ∈ m.divisors) :
    m / d ∈ m.divisors := by
  exact Nat.mem_divisors.mpr
    ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), Nat.ne_zero_of_mem_divisors hd⟩

/-- Complementation is an involution on the divisor finset. -/
lemma divisor_complement_involutive {m d : ℕ} (hd : d ∈ m.divisors) :
    m / (m / d) = d := by
  exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (Nat.ne_zero_of_mem_divisors hd)

/-- Divisors whose complement is small are in bijection with the small divisors.
This equality also holds for `m = 0`, when both finsets are empty. -/
lemma card_paired_divisors_eq_small (m N : ℕ) :
    (m.divisors.filter (fun d ↦ m / d ≤ N)).card =
      (m.divisors.filter (fun d ↦ d ≤ N)).card := by
  refine Finset.card_bij' (fun d _ ↦ m / d) (fun d _ ↦ m / d) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd, hsmall⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨divisor_complement_mem hd, hsmall⟩
  · intro d hd
    obtain ⟨hd, hsmall⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr
      ⟨divisor_complement_mem hd, by simpa only [divisor_complement_involutive hd] using hsmall⟩
  · intro d hd
    exact divisor_complement_involutive (Finset.mem_filter.mp hd).1
  · intro d hd
    exact divisor_complement_involutive (Finset.mem_filter.mp hd).1

/-- Under the strict square bound, a divisor and its complement cannot both be small. -/
lemma small_divisors_disjoint_paired (m N : ℕ) (h : N * N < m) :
    Disjoint (m.divisors.filter (fun d ↦ d ≤ N))
      (m.divisors.filter (fun d ↦ m / d ≤ N)) := by
  apply Finset.disjoint_left.mpr
  intro d hd hc
  obtain ⟨hd, hsmall⟩ := Finset.mem_filter.mp hd
  have hcomp := (Finset.mem_filter.mp hc).2
  have hle : m ≤ N * N := calc
    m = d * (m / d) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
    _ ≤ N * N := Nat.mul_le_mul hsmall hcomp
  exact (not_le_of_gt h) hle

/-- The three divisor parts cover the divisor finset. Disjointness of the first
two parts requires the strict square bound, but the covering identity does not. -/
lemma divisors_eq_small_union_paired_union_middle (m N : ℕ) :
    m.divisors =
      (m.divisors.filter (fun d ↦ d ≤ N)) ∪
        (m.divisors.filter (fun d ↦ m / d ≤ N)) ∪
        (m.divisors.filter (fun d ↦ N < d ∧ N < m / d)) := by
  ext d
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hd
    by_cases hsmall : d ≤ N
    · exact Or.inl (Or.inl ⟨hd, hsmall⟩)
    · by_cases hcomp : m / d ≤ N
      · exact Or.inl (Or.inr ⟨hd, hcomp⟩)
      · exact Or.inr ⟨hd, Nat.lt_of_not_ge hsmall, Nat.lt_of_not_ge hcomp⟩
  · rintro ((⟨hd, _⟩ | ⟨hd, _⟩) | ⟨hd, _⟩) <;> exact hd

/-- Exact divisor decomposition, with a symmetric condition on the middle part.
In particular, `N * N < m` implies `m > 0`; no separate positivity assumption is needed. -/
theorem sigma_zero_eq_two_mul_small_add_middle (m N : ℕ) (h : N * N < m) :
    ArithmeticFunction.sigma 0 m =
      2 * (m.divisors.filter (fun d ↦ d ≤ N)).card +
        (m.divisors.filter (fun d ↦ N < d ∧ N < m / d)).card := by
  have hmiddle : Disjoint
      ((m.divisors.filter (fun d ↦ d ≤ N)) ∪
        (m.divisors.filter (fun d ↦ m / d ≤ N)))
      (m.divisors.filter (fun d ↦ N < d ∧ N < m / d)) := by
    apply Finset.disjoint_left.mpr
    intro d hd hm
    have hm' := (Finset.mem_filter.mp hm).2
    rcases Finset.mem_union.mp hd with hd | hd
    · exact (not_le_of_gt hm'.1) (Finset.mem_filter.mp hd).2
    · exact (not_le_of_gt hm'.2) (Finset.mem_filter.mp hd).2
  have hcard := congrArg Finset.card (divisors_eq_small_union_paired_union_middle m N)
  rw [Finset.card_union_of_disjoint hmiddle,
    Finset.card_union_of_disjoint (small_divisors_disjoint_paired m N h),
    card_paired_divisors_eq_small] at hcard
  simpa only [ArithmeticFunction.sigma_zero_apply, two_mul] using hcard

/-- Real-valued finite-sum version, with cutoff `n` in the summand at `g n`. -/
theorem sum_sigma_zero_eq_two_mul_small_add_middle (g : ℕ → ℕ) (s : Finset ℕ)
    (h : ∀ n ∈ s, n * n < g n) :
    (∑ n ∈ s, (ArithmeticFunction.sigma 0 (g n) : ℝ)) =
      2 * (∑ n ∈ s, (((g n).divisors.filter (fun d ↦ d ≤ n)).card : ℝ)) +
        ∑ n ∈ s,
          (((g n).divisors.filter (fun d ↦ n < d ∧ n < g n / d)).card : ℝ) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  exact_mod_cast sigma_zero_eq_two_mul_small_add_middle (g n) n (h n hn)

/-- The sum identity can be divided by any real normalizer, including zero. -/
theorem sum_sigma_zero_div_eq_two_mul_small_add_middle
    (g : ℕ → ℕ) (s : Finset ℕ) (w : ℝ) (h : ∀ n ∈ s, n * n < g n) :
    (∑ n ∈ s, (ArithmeticFunction.sigma 0 (g n) : ℝ)) / w =
      2 * ((∑ n ∈ s, (((g n).divisors.filter (fun d ↦ d ≤ n)).card : ℝ)) / w) +
        (∑ n ∈ s,
          (((g n).divisors.filter (fun d ↦ n < d ∧ n < g n / d)).card : ℝ)) / w := by
  rw [sum_sigma_zero_eq_two_mul_small_add_middle g s h, add_div, mul_div_assoc]

/-- Limits of normalized small and middle sums give the limit of the total sum.
The indexing finsets and real normalizer are arbitrary; for the usual partial
sums one can take `s N = Finset.Iic N` and `w N = (N : ℝ) * Real.log (N : ℝ)`.
The strict square bound is required only eventually for all terms being summed. -/
theorem tendsto_sum_sigma_zero_normalized
    (g : ℕ → ℕ) (s : ℕ → Finset ℕ) (w : ℕ → ℝ) (A B : ℝ)
    (h : ∀ᶠ N : ℕ in atTop, ∀ n ∈ s N, n * n < g n)
    (hsmall : Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ s N, (((g n).divisors.filter (fun d ↦ d ≤ n)).card : ℝ)) / w N)
      atTop (𝓝 A))
    (hmiddle : Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ s N,
          (((g n).divisors.filter (fun d ↦ n < d ∧ n < g n / d)).card : ℝ)) / w N)
      atTop (𝓝 B)) :
    Tendsto
      (fun N : ℕ ↦ (∑ n ∈ s N, (ArithmeticFunction.sigma 0 (g n) : ℝ)) / w N)
      atTop (𝓝 (2 * A + B)) := by
  apply ((hsmall.const_mul 2).add hmiddle).congr'
  filter_upwards [h] with N hN
  exact (sum_sigma_zero_div_eq_two_mul_small_add_middle g (s N) (w N) hN).symm

/-- Once the normalized small sum tends to `A`, a total limit `c` is equivalent
to a middle limit `c - 2 * A`, for any real normalization and indexing finsets. -/
theorem tendsto_sum_sigma_zero_normalized_iff
    (g : ℕ → ℕ) (s : ℕ → Finset ℕ) (w : ℕ → ℝ) (A c : ℝ)
    (h : ∀ᶠ N : ℕ in atTop, ∀ n ∈ s N, n * n < g n)
    (hsmall : Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ s N, (((g n).divisors.filter (fun d ↦ d ≤ n)).card : ℝ)) / w N)
      atTop (𝓝 A)) :
    Tendsto
      (fun N : ℕ ↦ (∑ n ∈ s N, (ArithmeticFunction.sigma 0 (g n) : ℝ)) / w N)
      atTop (𝓝 c) ↔
    Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ s N,
          (((g n).divisors.filter (fun d ↦ n < d ∧ n < g n / d)).card : ℝ)) / w N)
      atTop (𝓝 (c - 2 * A)) := by
  constructor
  · intro htotal
    apply (htotal.sub (hsmall.const_mul 2)).congr'
    filter_upwards [h] with N hN
    rw [sum_sigma_zero_div_eq_two_mul_small_add_middle g (s N) (w N) hN,
      add_sub_cancel_left]
  · intro hmiddle
    simpa only [add_sub_cancel] using
      tendsto_sum_sigma_zero_normalized g s w A (c - 2 * A) h hsmall hmiddle

/-- The exact limit reduction for the usual inclusive partial sums. Only an
*eventual* square bound on `g n` is needed; all exceptional initial values are
removed by the finite-prefix lemma. -/
theorem tendsto_sigma_zero_Iic_normalized_iff
    (g : ℕ → ℕ) (h : ∀ᶠ n : ℕ in atTop, n * n < g n) (A c : ℝ)
    (hsmall : Tendsto
      (fun N : ℕ ↦
        (∑ n ≤ N, (((g n).divisors.filter (fun d ↦ d ≤ n)).card : ℝ)) /
          ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 A)) :
    Tendsto
      (fun N : ℕ ↦ (∑ n ≤ N, (ArithmeticFunction.sigma 0 (g n) : ℝ)) /
        ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 c) ↔
    Tendsto
      (fun N : ℕ ↦
        (∑ n ≤ N,
          (((g n).divisors.filter (fun d ↦ n < d ∧ n < g n / d)).card : ℝ)) /
            ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 (c - 2 * A)) := by
  let b : ℕ → ℝ := fun n ↦
    2 * (((g n).divisors.filter (fun d ↦ d ≤ n)).card : ℝ) +
      (((g n).divisors.filter (fun d ↦ n < d ∧ n < g n / d)).card : ℝ)
  have heq : (fun n ↦ (ArithmeticFunction.sigma 0 (g n) : ℝ)) =ᶠ[atTop] b := by
    filter_upwards [h] with n hn
    dsimp only [b]
    exact_mod_cast sigma_zero_eq_two_mul_small_add_middle (g n) n hn
  rw [tendsto_normalized_sum_iff_of_eventuallyEq _ b heq c]
  have hb (N : ℕ) :
      (∑ n ≤ N, b n) / ((N : ℝ) * Real.log (N : ℝ)) =
        2 * ((∑ n ≤ N, (((g n).divisors.filter (fun d ↦ d ≤ n)).card : ℝ)) /
          ((N : ℝ) * Real.log (N : ℝ))) +
        (∑ n ≤ N,
          (((g n).divisors.filter (fun d ↦ n < d ∧ n < g n / d)).card : ℝ)) /
            ((N : ℝ) * Real.log (N : ℝ)) := by
    simp only [b, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  constructor
  · intro htotal
    apply (htotal.sub (hsmall.const_mul 2)).congr'
    exact Eventually.of_forall fun N ↦ by dsimp only; rw [hb]; ring
  · intro hmiddle
    have hlim := (hsmall.const_mul 2).add hmiddle
    simp only [add_sub_cancel] at hlim
    apply hlim.congr'
    exact Eventually.of_forall fun N ↦ (hb N).symm

end Erdos975
