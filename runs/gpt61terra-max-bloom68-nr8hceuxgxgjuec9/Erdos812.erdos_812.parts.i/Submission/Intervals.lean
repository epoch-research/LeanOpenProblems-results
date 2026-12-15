import Submission.Frequency

/-!
# Large Ramsey ratios in multiplicative index intervals

The elementary exponential lower and upper bounds for diagonal Ramsey numbers
force a ratio to be large somewhere in a prescribed multiplicative window.  In
particular, the ratio is strictly greater than `9/8` at some `k ∈ [n, 6n)` for
every `n ≥ 1`.  More generally, every real threshold below `sqrt 2` is exceeded
in a window with an explicit multiplier depending only on that threshold.
These are partial results, not the eventual pointwise ratio bound asked for by
Erdős problem 812.
-/

open Combinatorics

namespace IntervalRamsey

/-- A scale inequality gives a large consecutive ratio within a window.
The window multiplier is the even integer `2 * (m + 1)`. -/
theorem ratio_in_window_of_pow_bound (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (r : ℝ) (hr : 0 ≤ r)
    (hscale : 4 * r ^ (2 * m + 1) ≤ 2 ^ (m + 1)) :
    ∃ k : ℕ, n ≤ k ∧ k < 2 * (m + 1) * n ∧
      r < (hypergraphRamsey 2 (k + 1) : ℝ) / (hypergraphRamsey 2 k : ℝ) := by
  classical
  by_contra h
  have hratio (k : ℕ) (hkn : n ≤ k) (hkupper : k < 2 * (m + 1) * n) :
      (hypergraphRamsey 2 (k + 1) : ℝ) / (hypergraphRamsey 2 k : ℝ) ≤ r :=
    le_of_not_gt (fun hk => h ⟨k, hkn, hkupper, hk⟩)
  have hstep (k : ℕ) (hkn : n ≤ k) (hkupper : k < 2 * (m + 1) * n) :
      (hypergraphRamsey 2 (k + 1) : ℝ) ≤ r * (hypergraphRamsey 2 k : ℝ) := by
    have hkpos : 0 < hypergraphRamsey 2 k :=
      lt_of_lt_of_le (by omega : 0 < k) (FrequencyRamsey.le_ramsey k)
    have hkpos' : (0 : ℝ) < (hypergraphRamsey 2 k : ℝ) := by exact_mod_cast hkpos
    exact (div_le_iff₀ hkpos').mp (hratio k hkn hkupper)
  let steps := (2 * m + 1) * n
  have hindex : n + steps = 2 * (m + 1) * n := by
    dsimp [steps]
    ring
  have htel : ∀ j : ℕ, j ≤ steps →
      (hypergraphRamsey 2 (n + j) : ℝ) ≤ (hypergraphRamsey 2 n : ℝ) * r ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hjlt : j < steps := by omega
      have hkupper : n + j < 2 * (m + 1) * n := by rw [← hindex]; omega
      have hnext := hstep (n + j) (by omega) hkupper
      calc
        (hypergraphRamsey 2 (n + (j + 1)) : ℝ) =
            (hypergraphRamsey 2 ((n + j) + 1) : ℝ) := by rw [Nat.add_assoc]
        _ ≤ r * (hypergraphRamsey 2 (n + j) : ℝ) := hnext
        _ ≤ r * ((hypergraphRamsey 2 n : ℝ) * r ^ j) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) hr
        _ = (hypergraphRamsey 2 n : ℝ) * r ^ (j + 1) := by rw [pow_succ]; ring
  have htel_end := htel steps le_rfl
  rw [hindex] at htel_end
  have hbase : (hypergraphRamsey 2 n : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast hypergraphRamsey_two_le_four_pow n
  have hidx : 3 ≤ 2 * (m + 1) * n := by
    calc
      3 ≤ 2 * (m + 1) := by omega
      _ ≤ 2 * (m + 1) * n := Nat.le_mul_of_pos_right _ (by omega)
  have hlowerNat := ExponentialRamsey.two_pow_half_lt_ramsey (2 * (m + 1) * n) hidx
  have hdiv : 2 * (m + 1) * n / 2 = (m + 1) * n := by
    rw [show 2 * (m + 1) * n = 2 * ((m + 1) * n) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [hdiv] at hlowerNat
  have hlower : (2 : ℝ) ^ ((m + 1) * n) <
      (hypergraphRamsey 2 (2 * (m + 1) * n) : ℝ) := by exact_mod_cast hlowerNat
  have hupper : (hypergraphRamsey 2 (2 * (m + 1) * n) : ℝ) ≤
      (2 : ℝ) ^ ((m + 1) * n) := by
    calc
      (hypergraphRamsey 2 (2 * (m + 1) * n) : ℝ) ≤
          (hypergraphRamsey 2 n : ℝ) * r ^ steps := htel_end
      _ ≤ (4 : ℝ) ^ n * r ^ steps :=
        mul_le_mul_of_nonneg_right hbase (pow_nonneg hr _)
      _ = (4 * r ^ (2 * m + 1)) ^ n := by
        dsimp [steps]
        rw [pow_mul, mul_pow]
      _ ≤ ((2 : ℝ) ^ (m + 1)) ^ n :=
        pow_le_pow_left₀ (by positivity) hscale n
      _ = (2 : ℝ) ^ ((m + 1) * n) := by rw [pow_mul]
  exact (not_le_of_gt hlower) hupper

/-- For every positive `n`, some consecutive diagonal Ramsey ratio in
`[n, 6n)` is strictly larger than `9/8`. -/
theorem nine_eighths_ratio_in_window (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, n ≤ k ∧ k < 6 * n ∧
      (9 : ℝ) / 8 < (hypergraphRamsey 2 (k + 1) : ℝ) / (hypergraphRamsey 2 k : ℝ) := by
  have hscale : 4 * ((9 : ℝ) / 8) ^ 5 < (2 : ℝ) ^ 3 := by norm_num
  simpa using ratio_in_window_of_pow_bound n 2 hn (by norm_num) ((9 : ℝ) / 8)
    (by norm_num) (by simpa only [Nat.reduceMul, Nat.reduceAdd] using hscale.le)

/-- For a threshold `r < sqrt 2`, this even integer is an explicit window
multiplier.  The maximum with zero also accommodates negative thresholds. -/
noncomputable def windowMultiplier (r : ℝ) : ℕ :=
  2 * (⌈(2 * max r 0) / (1 - (max r 0) ^ 2 / 2)⌉₊ + 2)

/-- A Bernoulli-based bound on the decay of `x ^ m` when `0 ≤ x ≤ 1`. -/
private lemma pow_decay (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 + (m : ℝ) * (1 - x)) * x ^ m ≤ 1 := by
  let d : ℝ := 1 - x
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hxd : x * (1 + d) ≤ 1 := by
    dsimp [d]
    nlinarith [sq_nonneg (1 - x)]
  have hpow : (x * (1 + d)) ^ m ≤ 1 := by
    simpa using pow_le_pow_left₀ (mul_nonneg hx0 (by linarith)) hxd m
  have hbern : 1 + (m : ℝ) * d ≤ (1 + d) ^ m :=
    one_add_mul_le_pow (by linarith) m
  calc
    (1 + (m : ℝ) * (1 - x)) * x ^ m = (1 + (m : ℝ) * d) * x ^ m := rfl
    _ ≤ (1 + d) ^ m * x ^ m := mul_le_mul_of_nonneg_right hbern (pow_nonneg hx0 _)
    _ = (x * (1 + d)) ^ m := by rw [mul_pow]; ring
    _ ≤ 1 := hpow

/-- Every real threshold below `sqrt 2` is exceeded in a window with an
explicit multiplier depending only on that threshold, uniformly in `n`.
In particular this applies to every rational threshold below `sqrt 2`. -/
theorem below_sqrt_two_ratio_in_window (r : ℝ) (hr : r < Real.sqrt 2)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, n ≤ k ∧ k < windowMultiplier r * n ∧
      r < (hypergraphRamsey 2 (k + 1) : ℝ) / (hypergraphRamsey 2 k : ℝ) := by
  let s : ℝ := max r 0
  have hs0 : 0 ≤ s := le_max_right r 0
  have hsupper : s < Real.sqrt 2 := max_lt_iff.mpr ⟨hr, by positivity⟩
  have hs2 : s ^ 2 < 2 := by
    have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hsqrt0 := Real.sqrt_nonneg 2
    nlinarith
  let d : ℝ := 1 - s ^ 2 / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let m : ℕ := ⌈2 * s / d⌉₊ + 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hceil : 2 * s / d ≤ (m : ℝ) := by
    have h := Nat.le_ceil (2 * s / d)
    dsimp [m]
    push_cast
    linarith
  have hfactor : 2 * s ≤ 1 + (m : ℝ) * d := by
    have h := (div_le_iff₀ hd).mp hceil
    linarith
  have hdecay : (1 + (m : ℝ) * d) * (s ^ 2 / 2) ^ m ≤ 1 := by
    dsimp [d]
    apply pow_decay
    · positivity
    · linarith
  have hsmall : 2 * s * (s ^ 2 / 2) ^ m ≤ 1 :=
    (mul_le_mul_of_nonneg_right hfactor (by positivity)).trans hdecay
  have hsmall' : 2 * s * (s ^ 2) ^ m / (2 : ℝ) ^ m ≤ 1 := by
    simpa only [div_pow, ← mul_div_assoc] using hsmall
  have hnum : 2 * s * (s ^ 2) ^ m ≤ (2 : ℝ) ^ m := by
    have h := (div_le_iff₀ (show (0 : ℝ) < 2 ^ m by positivity)).mp hsmall'
    simpa using h
  have hscale : 4 * s ^ (2 * m + 1) ≤ (2 : ℝ) ^ (m + 1) := by
    calc
      4 * s ^ (2 * m + 1) = 2 * (2 * s * (s ^ 2) ^ m) := by
        rw [pow_add, pow_mul]
        ring
      _ ≤ 2 * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hnum (by norm_num)
      _ = (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  obtain ⟨k, hkn, hkupper, hkratio⟩ :=
    ratio_in_window_of_pow_bound n m hn hm s hs0 hscale
  refine ⟨k, hkn, ?_, lt_of_le_of_lt (le_max_left r 0) hkratio⟩
  simpa [windowMultiplier, m, d, s, Nat.add_assoc] using hkupper

end IntervalRamsey

#print axioms IntervalRamsey.ratio_in_window_of_pow_bound
#print axioms IntervalRamsey.nine_eighths_ratio_in_window
#print axioms IntervalRamsey.below_sqrt_two_ratio_in_window
