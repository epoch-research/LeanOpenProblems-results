import Submission.APSeed322
import Submission.AllStretchGeneric322

/-!
# Stretched-exponential lower bounds in every degree

For every fixed `k ≥ 2`, the representation count exceeds a stretched
exponential of `log n` infinitely often. This is subpolynomial in `n` and
therefore does **not** prove the fixed-power conjecture in the specification.
The argument uses quantitative primes in arithmetic progressions, Hensel
lifting, coordinatewise CRT, and a finite pigeonhole count. It does not use
either sorry-backed declaration in the specification.
-/

open Filter

namespace AllStretch322

/-- Explicit quantitative form, with a constant depending on the degree. -/
theorem quantitative (k : ℕ) (hk : 2 ≤ k) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ s : ℕ, 1 ≤ s →
      ∃ n : ℕ, s ≤ n ∧ n ≤ 2 ^ ((s + D) ^ D) ∧
        2 ^ s ≤ Erdos322.representationCount k n := by
  obtain ⟨C, hCpos, hC⟩ := APSeed322.seeded_primes_le_pow24 k hk
  exact AllStretchGeneric322.seeded_quantitative k C hk hCpos hC

/-- Every degree has a stretched-exponential multiplicity lower bound on an
infinite sequence of targets. -/
theorem stretched_growth (k : ℕ) (hk : 2 ≤ k) :
    ∃ D : ℕ, 2 ≤ D ∧
      {n : ℕ | Real.exp ((Real.log 2 / 4) *
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / D)) <
        (Erdos322.representationCount k n : ℝ)}.Infinite := by
  obtain ⟨C, hCpos, hC⟩ := APSeed322.seeded_primes_le_pow24 k hk
  exact AllStretchGeneric322.seeded_stretched_growth k C hk hCpos hC

/-- The previous result covers every exponent in the original conjecture. -/
theorem all_exponents_stretched_growth :
    ∀ k : ℕ, 3 ≤ k → ∃ D : ℕ, 2 ≤ D ∧
      {n : ℕ | Real.exp ((Real.log 2 / 4) *
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / D)) <
        (Erdos322.representationCount k n : ℝ)}.Infinite := by
  intro k hk
  exact stretched_growth k (by omega)

/-- The stretched exponential above is eventually below every fixed positive
power. This explicitly records why the partial bound does not settle the
original conjecture. -/
theorem stretched_is_subpower (D : ℕ) (hD : 2 ≤ D) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp ((Real.log 2 / 4) *
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / D)) < (n : ℝ) ^ c := by
  have hDreal : (1 : ℝ) < D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have halpha : (1 : ℝ) / D < 1 := (div_lt_one hDpos).mpr hDreal
  have hgap : 0 < 1 - (1 : ℝ) / D := by linarith
  have ht := (tendsto_rpow_atTop hgap).comp
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop))
  have hlarge : ∀ᶠ n : ℕ in atTop,
      (Real.log 2 / 4) / c < (Real.log (n : ℝ)) ^ (1 - (1 : ℝ) / D) :=
    ht.eventually (eventually_gt_atTop _)
  filter_upwards [hlarge, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnreal
  have hfactor : 0 < (Real.log (n : ℝ)) ^ ((1 : ℝ) / D) :=
    Real.rpow_pos_of_pos hlog _
  have hscaled : (Real.log 2 / 4) <
      c * (Real.log (n : ℝ)) ^ (1 - (1 : ℝ) / D) := by
    have h := (div_lt_iff₀ hc).mp hn
    nlinarith
  have hscaled' := mul_lt_mul_of_pos_right hscaled hfactor
  have hmul : (Real.log (n : ℝ)) ^ (1 - (1 : ℝ) / D) *
      (Real.log (n : ℝ)) ^ ((1 : ℝ) / D) = Real.log (n : ℝ) := by
    rw [← Real.rpow_add hlog]
    have hh : (1 : ℝ) - 1 / D + 1 / D = 1 := by ring
    rw [hh, Real.rpow_one]
  rw [Real.rpow_def_of_pos hnpos]
  apply Real.exp_lt_exp.mpr
  have : (Real.log 2 / 4) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / D) <
      c * Real.log (n : ℝ) := by
    nlinarith [hmul]
  linarith

end AllStretch322
