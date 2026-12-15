import Mathlib

/-!
A self-contained finite rational exclusion for the factorial-minus-one series.
This file does not import or use the irrationality conjecture.
-/

namespace Erdos68Finite

noncomputable def term (n : ℕ) : ℝ := 1 / ((n + 2).factorial - 1 : ℝ)

noncomputable def series : ℝ := ∑' n : ℕ, term n

noncomputable def partialSum (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, term n

lemma factorial_lower (n : ℕ) : (2 : ℝ) ≤ ((n + 2).factorial : ℝ) := by
  have hn : 2 ≤ (n + 2).factorial := by
    simpa using (Nat.factorial_le (show 2 ≤ n + 2 by omega))
  exact_mod_cast hn

lemma term_pos (n : ℕ) : 0 < term n := by
  have h := factorial_lower n
  unfold term
  have : 0 < ((n + 2).factorial : ℝ) - 1 := by linarith
  positivity

lemma term_le (n : ℕ) : term n ≤ 2 * (1 / ((n + 2).factorial : ℝ)) := by
  have h := factorial_lower n
  have h₁ : 0 < ((n + 2).factorial : ℝ) - 1 := by linarith
  have h₂ : 0 < ((n + 2).factorial : ℝ) := by linarith
  unfold term
  rw [mul_one_div]
  apply (div_le_div_iff₀ h₁ h₂).2
  nlinarith

lemma series_summable : Summable term := by
  have hb : Summable (fun n : ℕ => 1 / (n.factorial : ℝ)) := by
    simpa only [one_pow] using (Real.summable_pow_div_factorial 1)
  have hs : Summable (fun n : ℕ => 1 / ((n + 2).factorial : ℝ)) :=
    (summable_nat_add_iff 2).2 hb
  apply Summable.of_nonneg_of_le (fun n => (term_pos n).le) term_le
  exact hs.mul_left 2

/-- The ratio of two consecutive terms is at most `1/(n+3)`. -/
lemma term_succ_le (n : ℕ) :
    term (n + 1) ≤ term n / ((n : ℝ) + 3) := by
  have hp : 0 < ((n + 2).factorial : ℝ) - 1 := by
    have := factorial_lower n
    linarith
  have h3 : (1 : ℝ) ≤ (n : ℝ) + 3 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hfac : ((n + 1 + 2).factorial : ℝ) =
      ((n : ℝ) + 3) * ((n + 2).factorial : ℝ) := by
    have h := Nat.factorial_succ (n + 2)
    have h' : (n + 1 + 2).factorial = (n + 3) * (n + 2).factorial := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    exact_mod_cast h'
  unfold term
  rw [div_div]
  apply one_div_le_one_div_of_le (mul_pos hp (by linarith))
  rw [hfac]
  nlinarith

/-- A geometric bound on the whole tail beginning at index `N`. -/
theorem tail_le (N : ℕ) :
    (∑' k : ℕ, term (N + k)) ≤
      (((N : ℝ) + 3) / ((N : ℝ) + 2)) * term N := by
  let r : ℝ := 1 / ((N : ℝ) + 3)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    apply (div_lt_one (by positivity)).2
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hstep (k : ℕ) : term (N + (k + 1)) ≤ term (N + k) * r := by
    have hle : (1 : ℝ) / ((N + k : ℝ) + 3) ≤ r := by
      dsimp [r]
      apply one_div_le_one_div_of_le (by positivity)
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    calc
      term (N + (k + 1)) = term ((N + k) + 1) := by rw [Nat.add_assoc]
      _ ≤ term (N + k) / ((N + k : ℝ) + 3) := by simpa only [Nat.cast_add] using term_succ_le (N + k)
      _ = term (N + k) * (1 / ((N + k : ℝ) + 3)) := by ring
      _ ≤ term (N + k) * r := mul_le_mul_of_nonneg_left hle (term_pos _).le
  have hpw (k : ℕ) : term (N + k) ≤ term N * r ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        term (N + (k + 1)) ≤ term (N + k) * r := hstep k
        _ ≤ (term N * r ^ k) * r := mul_le_mul_of_nonneg_right ih hr0
        _ = term N * r ^ (k + 1) := by rw [pow_succ, mul_assoc]
  have hs : Summable (fun k : ℕ => term (N + k)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff N).2 series_summable
  have hgeom := summable_geometric_of_lt_one hr0 hr1
  have ht := hs.tsum_le_tsum hpw (hgeom.mul_left (term N))
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1] at ht
  have heval : (1 - r)⁻¹ = ((N : ℝ) + 3) / ((N : ℝ) + 2) := by
    dsimp [r]
    have h3 : ((N : ℝ) + 3) ≠ 0 := by positivity
    have h2 : ((N : ℝ) + 2) ≠ 0 := by positivity
    have h : 1 - 1 / ((N : ℝ) + 3) = ((N : ℝ) + 2) / ((N : ℝ) + 3) := by
      field_simp
      ring
    rw [h, inv_div]
  rw [heval] at ht
  simpa only [mul_comm] using ht

/-- The tail estimate written without the abbreviation `term`. -/
theorem tail_le_explicit (N : ℕ) :
    (∑' k : ℕ, 1 / ((N + k + 2).factorial - 1 : ℝ)) ≤
      (((N : ℝ) + 3) / ((N : ℝ) + 2)) /
        ((N + 2).factorial - 1 : ℝ) := by
  simpa [term, div_eq_mul_inv] using (tail_le N)

/-- Every finite truncation is strictly below the infinite sum. -/
theorem partial_lt_series (N : ℕ) : partialSum N < series := by
  have hs : Summable (fun k : ℕ => term (k + N)) := (summable_nat_add_iff N).2 series_summable
  have hp : 0 < ∑' k : ℕ, term (k + N) :=
    hs.tsum_pos (fun k => (term_pos _).le) 0 (term_pos _)
  have hsum := series_summable.sum_add_tsum_nat_add N
  unfold partialSum series
  linarith

/-- Every truncation plus its geometric tail majorant bounds the sum. -/
theorem series_le_partial_add_tail (N : ℕ) :
    series ≤ partialSum N + (((N : ℝ) + 3) / ((N : ℝ) + 2)) * term N := by
  have h := tail_le N
  have hsum := series_summable.sum_add_tsum_nat_add N
  simp only [Nat.add_comm N] at h
  unfold partialSum series
  linarith

/-
`partialSum 29` ends with `1/(30! - 1)`; its tail begins with `1/(31! - 1)`.
We also record the certificate for index `N = 30` (ending at `31!`),
so both conventions for the cutoff are explicit.
-/
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

/-- Exact rational certificate, with the last included factorial equal to `30!`. -/
lemma factorial30_certificate :
    (139651711396 : ℝ) / 111409533325 < partialSum 29 ∧
    partialSum 29 + ((32 : ℝ) / 31) * term 29 <
      (1156659301401 : ℝ) / 922744674569 := by
  constructor <;>
    norm_num [partialSum, Finset.sum_range_succ, term, Nat.factorial]

/-- Exact rational certificate when the truncation index is `N = 30`. -/
lemma index30_certificate :
    (139651711396 : ℝ) / 111409533325 < partialSum 30 ∧
    partialSum 30 + ((33 : ℝ) / 32) * term 30 <
      (1156659301401 : ℝ) / 922744674569 := by
  constructor <;>
    norm_num [partialSum, Finset.sum_range_succ, term, Nat.factorial]

/-- The requested strict bracket, using the truncation ending with `30!`. -/
theorem farey_bracket :
    (139651711396 : ℝ) / 111409533325 <
      (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) ∧
    (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) <
      (1156659301401 : ℝ) / 922744674569 := by
  change (139651711396 : ℝ) / 111409533325 < series ∧
    series < (1156659301401 : ℝ) / 922744674569
  constructor
  · exact factorial30_certificate.1.trans (partial_lt_series 29)
  · have hu : series ≤ partialSum 29 + ((32 : ℝ) / 31) * term 29 := by
      convert series_le_partial_add_tail 29 using 1
      norm_num
    exact hu.trans_lt factorial30_certificate.2

/-- The endpoints are neighbors: upper numerator * lower denominator
    minus lower numerator * upper denominator is one. -/
theorem farey_determinant :
    (1156659301401 : ℤ) * 111409533325 -
      139651711396 * 922744674569 = 1 := by
  norm_num

/-- The mediant is inside the interval and has denominator the sum of the
endpoint denominators.  Thus the bound is sharp for this interval alone. -/
theorem mediant_certificate :
    let q : ℚ := 1296311012797 / 1034154207894
    q.den = 1034154207894 ∧
    (139651711396 : ℝ) / 111409533325 < (q : ℝ) ∧
    (q : ℝ) < (1156659301401 : ℝ) / 922744674569 := by
  norm_num

/-- For determinant-one neighbors, any strictly intermediate rational has
    denominator at least the sum of the endpoint denominators. -/
theorem farey_denominator_bound
    (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d)
    (hdet : c * b - a * d = 1) (q : ℚ)
    (hl : (a : ℝ) / (b : ℝ) < (q : ℝ))
    (hu : (q : ℝ) < (c : ℝ) / (d : ℝ)) :
    b + d ≤ (q.den : ℤ) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hqr : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def] at hl hu
  have hlr : (a : ℝ) * (q.den : ℝ) < (q.num : ℝ) * (b : ℝ) :=
    (div_lt_div_iff₀ hbr hqr).1 hl
  have hur : (q.num : ℝ) * (d : ℝ) < (c : ℝ) * (q.den : ℝ) :=
    (div_lt_div_iff₀ hqr hdr).1 hu
  have hli : a * (q.den : ℤ) < q.num * b := by exact_mod_cast hlr
  have hui : q.num * d < c * (q.den : ℤ) := by exact_mod_cast hur
  have hL : 1 ≤ q.num * b - a * (q.den : ℤ) := by omega
  have hU : 1 ≤ c * (q.den : ℤ) - q.num * d := by omega
  have hL' : d ≤ d * (q.num * b - a * (q.den : ℤ)) := by
    simpa using mul_le_mul_of_nonneg_left hL (le_of_lt hd)
  have hU' : b ≤ b * (c * (q.den : ℤ) - q.num * d) := by
    simpa using mul_le_mul_of_nonneg_left hU (le_of_lt hb)
  have hidentity :
      d * (q.num * b - a * (q.den : ℤ)) +
        b * (c * (q.den : ℤ) - q.num * d) = (q.den : ℤ) := by
    calc
      _ = (c * b - a * d) * (q.den : ℤ) := by ring
      _ = _ := by rw [hdet]; ring
  linarith

/-- Unconditional exclusion of every smaller reduced denominator. -/
theorem rational_denominator_bound (q : ℚ)
    (hq : (q : ℝ) = ∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) :
    1034154207894 ≤ q.den := by
  have hl := farey_bracket.1
  have hu := farey_bracket.2
  rw [← hq] at hl hu
  have h := farey_denominator_bound 139651711396 111409533325
    1156659301401 922744674569 (by norm_num) (by norm_num) farey_determinant q
    (by exact hl) (by exact hu)
  norm_num at h
  exact_mod_cast h

/-- Equivalently, no rational with smaller denominator is equal to the sum. -/
theorem no_rational_with_small_denominator (q : ℚ)
    (h : q.den < 1034154207894) :
    (q : ℝ) ≠ ∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ) := by
  intro hq
  exact (not_le_of_gt h) (rational_denominator_bound q hq)

/-- In particular, every rational value of the series has denominator greater than a trillion. -/
theorem rational_denominator_gt_trillion (q : ℚ)
    (hq : (q : ℝ) = ∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) :
    10^12 < q.den := by
  have h := rational_denominator_bound q hq
  omega

end Erdos68Finite
