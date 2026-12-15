import Submission.Counting

/-!
# Sparse edits and ordered representation counts

A set whose self-representation function is little-o of the logarithm has
counting function little-o of the square root of `N log N`.
-/

namespace Erdos66
open Filter AdditiveCombinatorics
open scoped Topology BigOperators

/-- An eventual pointwise logarithmic upper bound yields a counting bound. -/
theorem count_sq_eventually_le_of_sumRep_bound (A : Set ℕ) (c : ℝ) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, (sumRep A n : ℝ) ≤ (2 * c) * Real.log n) :
    ∀ᶠ N : ℕ in atTop,
      (count A N : ℝ) ^ 2 ≤ (15 * c) * (N : ℝ) * Real.log N := by
  classical
  obtain ⟨K, hK⟩ := h.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    tendsto_log_nat_atTop.eventually_ge_atTop (((K + 1 : ℕ) : ℝ) / c)] with N hN hlarge
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hKlog : ((K + 1 : ℕ) : ℝ) ≤ c * Real.log N := by
    have h' := (div_le_iff₀ hc).mp hlarge
    nlinarith
  have hpoint : ∀ n ∈ Finset.range (2 * N + 1),
      (sumRep A n : ℝ) ≤ 5 * c * Real.log N := by
    intro n hn
    have hnle : n ≤ 2 * N := by simpa using hn
    by_cases hnk : K ≤ n
    · have hrep := hK n hnk
      have hlog' := log_le_two_log_of_le_two_mul hN hnle
      have hmul := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ 2 * c by positivity)
      have hnonneg : 0 ≤ c * Real.log N := mul_nonneg hc.le hlog
      nlinarith
    · have hnat : sumRep A n ≤ K + 1 := by
        have hrep := sumRep_le_succ A n
        omega
      have hrep : (sumRep A n : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hnonneg : 0 ≤ c * Real.log N := mul_nonneg hc.le hlog
      nlinarith
  have hsum : (∑ n ∈ Finset.range (2 * N + 1), (sumRep A n : ℝ)) ≤
      (2 * (N : ℝ) + 1) * (5 * c * Real.log N) := by
    simpa [nsmul_eq_mul] using
      Finset.sum_le_card_nsmul (Finset.range (2 * N + 1))
        (fun n ↦ (sumRep A n : ℝ)) (5 * c * Real.log N) hpoint
  have hpair : (count A N : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.range (2 * N + 1), (sumRep A n : ℝ) := by
    exact_mod_cast count_sq_le_sum_sumRep A N
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hmul : (2 * (N : ℝ) + 1) * (5 * c * Real.log N) ≤
      (3 * (N : ℝ)) * (5 * c * Real.log N) := by
    apply mul_le_mul_of_nonneg_right (by linarith)
    positivity
  calc
    (count A N : ℝ) ^ 2 ≤ ∑ n ∈ Finset.range (2 * N + 1), (sumRep A n : ℝ) := hpair
    _ ≤ (2 * (N : ℝ) + 1) * (5 * c * Real.log N) := hsum
    _ ≤ (3 * (N : ℝ)) * (5 * c * Real.log N) := hmul
    _ = (15 * c) * (N : ℝ) * Real.log N := by ring

/-- If the ordered self-representations of `D` are `o(log n)`, then
`count D N` is `o(sqrt(N log N))` in squared, normalized form. -/
theorem sparse_edits_count_sq_div_tendsto_zero (D : Set ℕ)
    (h : Tendsto (fun n : ℕ ↦ (sumRep D n : ℝ) / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (count D N : ℝ)^2 / ((N : ℝ) * Real.log N))
      atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [] with N
    have hn : 0 ≤ (count D N : ℝ)^2 / ((N : ℝ) * Real.log N) :=
      div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg N))
    linarith
  · intro ε hε
    have hc : 0 < ε / 30 := by positivity
    have hrep : ∀ᶠ n : ℕ in atTop,
        (sumRep D n : ℝ) ≤ (2 * (ε / 30)) * Real.log n := by
      filter_upwards [h.eventually (Iio_mem_nhds (show (0 : ℝ) < 2 * (ε / 30) by positivity)),
        eventually_ge_atTop (2 : ℕ)] with n hn hn2
      have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
      exact (div_le_iff₀ hlog).mp hn.le
    filter_upwards [count_sq_eventually_le_of_sumRep_bound D (ε / 30) hc hrep,
      eventually_ge_atTop (2 : ℕ)] with N hN hN2
    have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN2)
    have hdenom : 0 < (N : ℝ) * Real.log N := by positivity
    have hdiv : (count D N : ℝ)^2 / ((N : ℝ) * Real.log N) ≤ 15 * (ε / 30) := by
      apply (div_le_iff₀ hdenom).2
      nlinarith [hN]
    linarith

end Erdos66
