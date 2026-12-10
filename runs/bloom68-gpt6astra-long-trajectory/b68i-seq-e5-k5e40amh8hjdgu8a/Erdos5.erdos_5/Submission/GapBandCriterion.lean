import FormalConjecturesUtil

/-!
# Exact rational-band criterion for normalized prime-gap limits

The complete subsequential-limit assertion is equivalent to hitting every positive
open rational band arbitrarily late. For prime gaps, this is equivalently a family
of strict inequalities after multiplying by the positive logarithm.
These are reductions only: no prime-gap occurrence estimate is assumed or established.
Neither admitted theorem from `Submission.Spec` is imported or used.
-/

open Filter Set Real
open scoped Topology

namespace PrimeGapBandCriterion

/-- A subsequence formulation of the desired complete finite limit set. -/
def AllNonnegativeLimits (u : ℕ → ℝ) : Prop :=
  ∀ C : ℝ, 0 ≤ C →
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => u (n i)) atTop (𝓝 C)

/-- Every open rational band in the positive half-line is hit arbitrarily late. -/
def RationalBands (u : ℕ → ℝ) : Prop :=
  ∀ a b : ℚ, 0 ≤ a → a < b → ∀ N : ℕ,
    ∃ n : ℕ, N ≤ n ∧ (a : ℝ) < u n ∧ u n < (b : ℝ)

theorem allNonnegativeLimits_iff_rationalBands (u : ℕ → ℝ) :
    AllNonnegativeLimits u ↔ RationalBands u := by
  constructor
  · intro h a b ha hab N
    have ha' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    obtain ⟨n, hn, ht⟩ := h (((a : ℝ) + (b : ℝ)) / 2) (by linarith)
    have hmem : Ioo (a : ℝ) (b : ℝ) ∈ 𝓝 (((a : ℝ) + (b : ℝ)) / 2) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    obtain ⟨i, hi, hband⟩ :=
      ((hn.tendsto_atTop.eventually (eventually_ge_atTop N)).and
        (ht.eventually hmem)).exists
    exact ⟨n i, hi, hband.1, hband.2⟩
  · intro h C hC
    apply MapClusterPt.tendsto_subseq
    rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
    intro ε hε
    rw [frequently_atTop]
    intro N
    rcases eq_or_lt_of_le hC with hC0 | hCpos
    · subst C
      obtain ⟨b, hb0, hbε⟩ := exists_rat_btwn hε
      have hb : (0 : ℚ) < b := by exact_mod_cast hb0
      obtain ⟨n, hn, hn0, hnb⟩ := h 0 b (by norm_num) hb N
      refine ⟨n, hn, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      simp only [Rat.cast_zero] at hn0
      constructor <;> linarith
    · have hlo : max (0 : ℝ) (C - ε) < C := max_lt hCpos (by linarith)
      obtain ⟨a, ha0, haC⟩ := exists_rat_btwn hlo
      obtain ⟨b, hCb, hbε⟩ := exists_rat_btwn (show C < C + ε by linarith)
      have ha : (0 : ℚ) ≤ a := by
        exact_mod_cast (le_max_left (0 : ℝ) (C - ε)).trans ha0.le
      have hab : a < b := by exact_mod_cast haC.trans hCb
      obtain ⟨n, hn, hna, hnb⟩ := h a b ha hab N
      refine ⟨n, hn, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have halower : C - ε < (a : ℝ) :=
        (le_max_right (0 : ℝ) (C - ε)).trans_lt ha0
      constructor <;> linarith

/-- An exact reduction of the original conjecture to real inequalities with rational endpoints.
The extra lower bound `2 ≤ n` merely removes the two zero logarithms. -/
theorem primeGap_limits_iff_rational_inequalities :
    AllNonnegativeLimits (fun n => (primeGap n : ℝ) / log (n : ℝ)) ↔
      ∀ a b : ℚ, 0 ≤ a → a < b → ∀ N : ℕ,
        ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
          (a : ℝ) * log (n : ℝ) < (primeGap n : ℝ) ∧
          (primeGap n : ℝ) < (b : ℝ) * log (n : ℝ) := by
  rw [allNonnegativeLimits_iff_rationalBands]
  constructor
  · intro h a b ha hab N
    obtain ⟨n, hn, hlo, hhi⟩ := h a b ha hab (max N 2)
    have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
    have hlog : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn2)
    exact ⟨n, (le_max_left N 2).trans hn, hn2,
      (lt_div_iff₀ hlog).mp hlo, (div_lt_iff₀ hlog).mp hhi⟩
  · intro h a b ha hab N
    obtain ⟨n, hn, hn2, hlo, hhi⟩ := h a b ha hab N
    have hlog : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn2)
    exact ⟨n, hn, (lt_div_iff₀ hlog).mpr hlo, (div_lt_iff₀ hlog).mpr hhi⟩

/-- Failure of the conjecture has a fixed rational open band that is eventually avoided. -/
theorem not_primeGap_limits_iff_eventual_rational_band_avoidance :
    ¬ AllNonnegativeLimits (fun n => (primeGap n : ℝ) / log (n : ℝ)) ↔
      ∃ a b : ℚ, 0 ≤ a ∧ a < b ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (primeGap n : ℝ) / log (n : ℝ) ≤ (a : ℝ) ∨
          (b : ℝ) ≤ (primeGap n : ℝ) / log (n : ℝ) := by
  rw [allNonnegativeLimits_iff_rationalBands]
  unfold RationalBands
  push Not
  constructor
  · rintro ⟨a, b, ha, hab, N, h⟩
    refine ⟨a, b, ha, hab, N, ?_⟩
    intro n hn
    by_cases hlo : (a : ℝ) < (primeGap n : ℝ) / log (n : ℝ)
    · exact Or.inr (h n hn hlo)
    · exact Or.inl (le_of_not_gt hlo)
  · rintro ⟨a, b, ha, hab, N, h⟩
    refine ⟨a, b, ha, hab, N, ?_⟩
    intro n hn hlo
    rcases h n hn with hle | hge
    · exact False.elim (not_lt_of_ge hle hlo)
    · exact hge


end PrimeGapBandCriterion
