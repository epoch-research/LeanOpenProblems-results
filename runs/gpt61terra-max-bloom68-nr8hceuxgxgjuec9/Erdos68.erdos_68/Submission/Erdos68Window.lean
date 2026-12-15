import Mathlib

/-!
# Factorial tail windows

The real series is `∑ n≥2, 1/(n!−1)` and `A N` is its rational finite sum
from `n = 2` through `n = N`.  For `N ≥ 3`, `scaled_tail_bounds` puts
`N! * (series - A N)` strictly between `1/(N+1)` and `1/N`.

A rational value for the series implies that, for all large `N`, the deficit
of `N! A N` to its integer ceiling lies in that same open window.  Conversely,
eventual window membership forces the factorial multiples of the series to
be unusually close to integers.  The lemma `rational_of_factorial_approximations`
uses the factorial recurrence and discreteness of the integers to prove
that such approximations force rationality.

For a completely finite integer test, write `N! A N = p/d` in lowest terms
with positive `d` and set `r = (-p) % d`.  The window is equivalent to
`d < (N+1)*r` and `N*r < d`.  Its complement therefore consists of the two
weak inequalities in `ModularEscape`.  All these finite tests are decidable.
-/

namespace Erdos68Window

noncomputable def term (n : ℕ) : ℝ := 1 / ((n + 2).factorial - 1 : ℝ)

noncomputable def series : ℝ := ∑' n : ℕ, term n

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


/-- The exact rational partial sum over 2 ≤ n ≤ N. -/
def A (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.Icc 2 N, 1 / ((n.factorial : ℚ) - 1)

/-- The exact (rational) distance from `N! A_N` up to its integer ceiling. -/
def deficit (N : ℕ) : ℚ :=
  (⌈(N.factorial : ℚ) * A N⌉ : ℚ) - (N.factorial : ℚ) * A N

/-- The proposed open rational window. -/
def InWindow (N : ℕ) : Prop :=
  1 / ((N : ℚ) + 1) < deficit N ∧ deficit N < 1 / (N : ℚ)

instance (N : ℕ) : Decidable (InWindow N) := by
  unfold InWindow
  infer_instance

lemma cast_A (N : ℕ) :
    (A N : ℝ) = ∑ k ∈ Finset.range (N - 1), term k := by
  unfold A
  rw [Rat.cast_sum, ← Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.sum_Ico_eq_sum_range]
  have h : N + 1 - 2 = N - 1 := by omega
  rw [h]
  apply Finset.sum_congr rfl
  intro k hk
  simp [term, Nat.add_comm]

lemma series_sub_A_eq_tsum (N : ℕ) :
    series - (A N : ℝ) = ∑' k : ℕ, term (N - 1 + k) := by
  rw [cast_A]
  have h := series_summable.sum_add_tsum_nat_add (N - 1)
  have htail : (∑' i : ℕ, term (i + (N - 1))) =
      (∑' i : ℕ, term (N - 1 + i)) := by
    apply tsum_congr
    intro i
    rw [Nat.add_comm]
  rw [htail] at h
  unfold series
  linarith

lemma factorial_gt_succ (N : ℕ) (hN : 3 ≤ N) : N + 1 < N.factorial := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    nlinarith [Nat.factorial_pos n]

lemma tail_geometric_at_cutoff (N : ℕ) (hN : 3 ≤ N) :
    series - (A N : ℝ) ≤ (((N : ℝ) + 2) / ((N : ℝ) + 1)) *
      (1 / (((N + 1).factorial : ℝ) - 1)) := by
  rw [series_sub_A_eq_tsum]
  have hidx : N - 1 + 2 = N + 1 := by omega
  have h3nat : N - 1 + 3 = N + 2 := by omega
  have h2nat : N - 1 + 2 = N + 1 := by omega
  have h3 : ((N - 1 : ℕ) : ℝ) + 3 = (N : ℝ) + 2 := by exact_mod_cast h3nat
  have h2 : ((N - 1 : ℕ) : ℝ) + 2 = (N : ℝ) + 1 := by exact_mod_cast h2nat
  simpa only [term, hidx, h3, h2] using tail_le (N - 1)

/-- The tail after the `N`th factorial, scaled by `N!`. -/
noncomputable def scaledTail (N : ℕ) : ℝ :=
  (N.factorial : ℝ) * (series - (A N : ℝ))

/-- Both inequalities are strict, including at the endpoint N = 3. -/
theorem scaled_tail_bounds (N : ℕ) (hN : 3 ≤ N) :
    1 / ((N : ℝ) + 1) < scaledTail N ∧ scaledTail N < 1 / (N : ℝ) := by
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hpF : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hF : (N : ℝ) + 1 < (N.factorial : ℝ) := by
    exact_mod_cast factorial_gt_succ N hN
  have hfac : ((N + 1).factorial : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ N
  have hpN : (0 : ℝ) < (N : ℝ) := by linarith
  have hpN1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hpden : (0 : ℝ) < ((N + 1).factorial : ℝ) - 1 := by
    rw [hfac]
    nlinarith
  have hidx : N - 1 + 2 = N + 1 := by omega
  have hs : Summable (fun k : ℕ => term (N - 1 + k)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff (N - 1)).2 series_summable
  have hfirst : (1 : ℝ) / (((N + 1).factorial : ℝ) - 1) ≤ series - (A N : ℝ) := by
    rw [series_sub_A_eq_tsum]
    have h := hs.le_tsum 0 (fun j _ => (term_pos _).le)
    simpa only [Nat.add_zero, term, hidx] using h
  have hlow : 1 / ((N : ℝ) + 1) <
      (N.factorial : ℝ) * (1 / (((N + 1).factorial : ℝ) - 1)) := by
    rw [mul_one_div, div_lt_div_iff₀ hpN1 hpden, hfac]
    nlinarith
  have hgeom := tail_geometric_at_cutoff N hN
  have hu : (N.factorial : ℝ) * ((((N : ℝ) + 2) / ((N : ℝ) + 1)) *
      (1 / (((N + 1).factorial : ℝ) - 1))) < 1 / (N : ℝ) := by
    have heq : (N.factorial : ℝ) * ((((N : ℝ) + 2) / ((N : ℝ) + 1)) *
      (1 / (((N + 1).factorial : ℝ) - 1))) =
      ((N.factorial : ℝ) * ((N : ℝ) + 2)) /
        (((N : ℝ) + 1) * (((N + 1).factorial : ℝ) - 1)) := by
      field_simp
    rw [heq, div_lt_div_iff₀ (mul_pos hpN1 hpden) hpN, hfac]
    nlinarith
  unfold scaledTail
  exact ⟨hlow.trans_le (mul_le_mul_of_nonneg_left hfirst hpF.le),
    (mul_le_mul_of_nonneg_left hgeom hpF.le).trans_lt hu⟩

/-- Transport the rational window inequalities to the real numbers. -/
lemma inWindow_iff_real (N : ℕ) :
    InWindow N ↔
      1 / ((N : ℝ) + 1) < (deficit N : ℝ) ∧ (deficit N : ℝ) < 1 / (N : ℝ) := by
  unfold InWindow
  have hleft : (1 / ((N : ℚ) + 1) < deficit N) ↔
      (1 / ((N : ℝ) + 1) < (deficit N : ℝ)) := by
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_natCast] using
      (Rat.cast_lt (K := ℝ) (p := 1 / ((N : ℚ) + 1)) (q := deficit N)).symm
  have hright : (deficit N < 1 / (N : ℚ)) ↔
      ((deficit N : ℝ) < 1 / (N : ℝ)) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
      (Rat.cast_lt (K := ℝ) (p := deficit N) (q := 1 / (N : ℚ))).symm
  exact and_congr hleft hright

/-- An integer numerator for a rational after multiplying by a large enough factorial. -/
lemma factorial_mul_rat_is_integer (q : ℚ) (N : ℕ) (hN : q.den ≤ N) :
    ∃ z : ℤ, (N.factorial : ℝ) * (q : ℝ) = (z : ℝ) := by
  have hdvd : q.den ∣ N.factorial := Nat.dvd_factorial q.den_pos hN
  obtain ⟨k, hk⟩ := hdvd
  have hden : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num q
  refine ⟨q.num * (k : ℤ), ?_⟩
  calc
    (N.factorial : ℝ) * (q : ℝ) = ((q : ℝ) * (q.den : ℝ)) * (k : ℝ) := by
      rw [hk, Nat.cast_mul]
      ring
    _ = (q.num : ℝ) * (k : ℝ) := by rw [hden]
    _ = ((q.num * (k : ℤ) : ℤ) : ℝ) := by push_cast; rfl

/-- If the scaled sum is integral, its integer is the ceiling of the scaled partial sum. -/
lemma scaled_tail_eq_deficit_of_integer (N : ℕ) (hN : 3 ≤ N)
    (z : ℤ) (hz : (N.factorial : ℝ) * series = z) :
    (deficit N : ℝ) = scaledTail N := by
  have hNpos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have htail := scaled_tail_bounds N hN
  have hsmall : scaledTail N < 1 := by
    apply htail.2.trans_le
    exact (div_le_one (by linarith : (0 : ℝ) < N)).2 hNpos
  have hpositive : 0 < scaledTail N := by
    have : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    linarith [htail.1]
  have hceilR : ⌈(N.factorial : ℝ) * (A N : ℝ)⌉ = z := by
    apply Int.ceil_eq_iff.mpr
    unfold scaledTail at hsmall hpositive
    constructor <;> nlinarith [hz]
  have hceilQ : ⌈(N.factorial : ℚ) * A N⌉ = z := by
    have hcast : ⌈(((N.factorial : ℚ) * A N : ℚ) : ℝ)⌉ = z := by
      simpa only [Rat.cast_mul, Rat.cast_natCast] using hceilR
    simpa only [Rat.ceil_cast] using hcast
  unfold deficit
  rw [hceilQ]
  push_cast
  unfold scaledTail
  rw [← hz]
  ring

/-- Necessity, with the explicit threshold `max 3 q.den`. -/
theorem rational_implies_window (q : ℚ) (hq : series = (q : ℝ))
    (N : ℕ) (hN : 3 ≤ N) (hden : q.den ≤ N) : InWindow N := by
  obtain ⟨z, hz⟩ := factorial_mul_rat_is_integer q N hden
  rw [← hq] at hz
  have hdef := scaled_tail_eq_deficit_of_integer N hN z hz
  apply (inWindow_iff_real N).mpr
  rw [hdef]
  exact scaled_tail_bounds N hN

/-- A rational value forces all sufficiently late finite windows to hold. -/
theorem rational_implies_eventually_window
    (h : ∃ q : ℚ, series = (q : ℝ)) : ∃ M : ℕ, ∀ N ≥ M, InWindow N := by
  obtain ⟨q, hq⟩ := h
  refine ⟨max 3 q.den, ?_⟩
  intro N hN
  exact rational_implies_window q hq N (le_trans (le_max_left _ _) hN)
    (le_trans (le_max_right _ _) hN)

/-- An infinite supply of finite modular-window escapes already proves irrationality. -/
theorem irrational_of_infinite_window_escapes
    (h : ∀ M : ℕ, ∃ N ≥ M, ¬ InWindow N) : Irrational series := by
  by_contra hi
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hi
  obtain ⟨M, hM⟩ := rational_implies_eventually_window ⟨q, hq⟩
  obtain ⟨N, hN, hescape⟩ := h M
  exact hescape (hM N hN)

/-- If all sufficiently large factorial multiples of `x` are within
`1/(2(n+1))` of integers, then `x` is rational. -/
theorem rational_of_factorial_approximations
    (x : ℝ) (z : ℕ → ℤ) (M : ℕ)
    (h : ∀ n ≥ M, |(z n : ℝ) - (n.factorial : ℝ) * x| <
      1 / (2 * ((n : ℝ) + 1))) :
    ∃ q : ℚ, x = (q : ℝ) := by
  let e : ℕ → ℝ := fun n => (z n : ℝ) - (n.factorial : ℝ) * x
  have hrec (n : ℕ) (hn : M ≤ n) :
      z (n + 1) = ((n + 1 : ℕ) : ℤ) * z n := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    have hb : |e n| < 1 / (2 * ((n : ℝ) + 1)) := h n hn
    have hmul : ((n : ℝ) + 1) * |e n| < 1 / 2 := by
      have hh := (lt_div_iff₀ hden).1 hb
      nlinarith
    have hnext : |e (n + 1)| < 1 / (2 : ℝ) := by
      have hh : |e (n + 1)| < 1 / (2 * (((n + 1 : ℕ) : ℝ) + 1)) :=
        h (n + 1) (by omega)
      have hratio : 1 / (2 * (((n + 1 : ℕ) : ℝ) + 1)) ≤ 1 / (2 : ℝ) := by
        apply one_div_le_one_div_of_le (by norm_num)
        push_cast
        nlinarith
      exact hh.trans_le hratio
    let d : ℤ := z (n + 1) - ((n + 1 : ℕ) : ℤ) * z n
    have hd : (d : ℝ) = e (n + 1) - ((n : ℝ) + 1) * e n := by
      dsimp [d, e]
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hdsmall : |(d : ℝ)| < 1 := by
      rw [hd]
      calc
        |e (n + 1) - ((n : ℝ) + 1) * e n| ≤
            |e (n + 1)| + |((n : ℝ) + 1) * e n| := abs_sub _ _
        _ = |e (n + 1)| + ((n : ℝ) + 1) * |e n| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        _ < 1 := by linarith
    have hdsmallInt : |d| < 1 := by exact_mod_cast hdsmall
    have hd0 : d = 0 := Int.abs_lt_one_iff.mp hdsmallInt
    exact sub_eq_zero.mp hd0
  have herec (n : ℕ) (hn : M ≤ n) : e (n + 1) = ((n : ℝ) + 1) * e n := by
    dsimp [e]
    rw [hrec n hn, Nat.factorial_succ]
    push_cast
    ring
  have hemono (n : ℕ) (hn : M ≤ n) : |e n| ≤ |e (n + 1)| := by
    rw [herec n hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (abs_nonneg (e n))]
  have hcompare (n : ℕ) (hn : M ≤ n) : |e M| ≤ |e n| := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (hemono n hn)
  have hevent : ∀ᶠ n : ℕ in Filter.atTop, |e M| ≤ 1 / ((n : ℝ) + 1) := by
    apply Filter.eventually_atTop.2
    refine ⟨M, ?_⟩
    intro n hn
    have hratio : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact (hcompare n hn).trans ((h n hn).le.trans hratio)
  have hzeroabs : |e M| = 0 := by
    apply le_antisymm _ (abs_nonneg _)
    exact ge_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) hevent
  have hzero : e M = 0 := abs_eq_zero.mp hzeroabs
  refine ⟨(z M : ℚ) / (M.factorial : ℚ), ?_⟩
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  apply (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero M)).2
  dsimp [e] at hzero
  nlinarith


/-- The width of the tail window is small enough for factorial rigidity. -/
lemma window_width_lt (N : ℕ) (hN : 3 ≤ N) :
    1 / (N : ℝ) - 1 / ((N : ℝ) + 1) < 1 / (2 * ((N : ℝ) + 1)) := by
  have hNreal : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hp1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have heq : 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) =
      1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
    field_simp [ne_of_gt hp, ne_of_gt hp1]
    ring
  rw [heq, div_lt_div_iff₀ (mul_pos hp hp1) (by positivity : (0 : ℝ) < 2 * ((N : ℝ) + 1))]
  nlinarith

/-- A window forces the factorial-scaled sum to lie very close to an integer. -/
lemma window_gives_factorial_approximation (N : ℕ) (hN : 3 ≤ N) (hwin : InWindow N) :
    |(⌈(N.factorial : ℚ) * A N⌉ : ℝ) - (N.factorial : ℝ) * series| <
      1 / (2 * ((N : ℝ) + 1)) := by
  have hwinR := (inWindow_iff_real N).mp hwin
  have htail := scaled_tail_bounds N hN
  have hwidth := window_width_lt N hN
  have heq : (⌈(N.factorial : ℚ) * A N⌉ : ℝ) - (N.factorial : ℝ) * series =
      (deficit N : ℝ) - scaledTail N := by
    unfold deficit scaledTail
    push_cast
    ring
  rw [heq, abs_lt]
  constructor <;> linarith [hwinR.1, hwinR.2, htail.1, htail.2]

/-- Exact rationality criterion: eventual membership in finite rational windows. -/
theorem rational_iff_eventually_window :
    (∃ q : ℚ, series = (q : ℝ)) ↔ ∃ M : ℕ, ∀ N ≥ M, InWindow N := by
  constructor
  · exact rational_implies_eventually_window
  · rintro ⟨M, hM⟩
    refine rational_of_factorial_approximations series
      (fun N => ⌈(N.factorial : ℚ) * A N⌉) (max M 3) ?_
    intro N hN
    exact window_gives_factorial_approximation N (le_trans (le_max_right _ _) hN)
      (hM N (le_trans (le_max_left _ _) hN))

/-- The complement of the open rational window, allowing equality at its endpoints. -/
def Escapes (N : ℕ) : Prop :=
  deficit N ≤ 1 / ((N : ℚ) + 1) ∨ 1 / (N : ℚ) ≤ deficit N

instance (N : ℕ) : Decidable (Escapes N) := by
  unfold Escapes
  infer_instance

lemma escapes_iff_not_window (N : ℕ) : Escapes N ↔ ¬ InWindow N := by
  unfold Escapes InWindow
  rw [not_and_or, not_lt, not_lt]

/-- A single escape at N excludes all rational candidates of denominator ≤ N. -/
theorem escape_excludes_small_denominator (N : ℕ) (hN : 3 ≤ N) (he : Escapes N)
    (q : ℚ) (hq : series = (q : ℝ)) : N < q.den := by
  by_contra h
  have hden : q.den ≤ N := Nat.le_of_not_gt h
  exact (escapes_iff_not_window N).mp he (rational_implies_window q hq N hN hden)

/-- Exact irrationality criterion using only finite rational modular-window escapes. -/
theorem irrational_iff_infinite_window_escapes :
    Irrational series ↔ ∀ M : ℕ, ∃ N ≥ M, Escapes N := by
  constructor
  · intro hi M
    by_contra hn
    have hevent : ∃ B : ℕ, ∀ N ≥ B, InWindow N := by
      refine ⟨M, ?_⟩
      intro N hNM
      by_contra hnot
      exact hn ⟨N, hNM, (escapes_iff_not_window N).mpr hnot⟩
    obtain ⟨q, hq⟩ := rational_iff_eventually_window.mpr hevent
    exact hi.ne_rat q hq
  · intro h
    apply irrational_of_infinite_window_escapes
    intro M
    obtain ⟨N, hN, he⟩ := h M
    exact ⟨N, hN, (escapes_iff_not_window N).mp he⟩

/-- The deficit to the next integer is the negative numerator modulo the denominator. -/
theorem ceil_deficit_mod (q : ℚ) :
    (⌈q⌉ : ℚ) - q =
      ((-q.num % (q.den : ℤ) : ℤ) : ℚ) / (q.den : ℚ) := by
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  apply (eq_div_iff hden).2
  rw [Int.emod_def, Rat.ceil_def']
  push_cast
  nlinarith

/-- Both open-window tests are comparisons of integers against one Euclidean remainder. -/
theorem window_mod_iff (q : ℚ) (N : ℕ) (hN : 0 < N) :
    (1 / ((N : ℚ) + 1) < (⌈q⌉ : ℚ) - q ∧
      (⌈q⌉ : ℚ) - q < 1 / (N : ℚ)) ↔
      ((q.den : ℤ) < ((N : ℤ) + 1) * (-q.num % (q.den : ℤ)) ∧
        (N : ℤ) * (-q.num % (q.den : ℤ)) < (q.den : ℤ)) := by
  rw [ceil_deficit_mod]
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hn : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hn1 : (0 : ℚ) < (N : ℚ) + 1 := by linarith
  rw [div_lt_div_iff₀ hn1 hd, div_lt_div_iff₀ hd hn]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · have h₁' : (q.den : ℚ) < ((N : ℚ) + 1) *
          ((-q.num % (q.den : ℤ) : ℤ) : ℚ) := by nlinarith
      exact_mod_cast h₁'
    · have h₂' : (N : ℚ) * ((-q.num % (q.den : ℤ) : ℤ) : ℚ) < (q.den : ℚ) := by nlinarith
      exact_mod_cast h₂'
  · rintro ⟨h₁, h₂⟩
    have h₁' : (q.den : ℚ) < ((N : ℚ) + 1) *
        ((-q.num % (q.den : ℤ) : ℤ) : ℚ) := by exact_mod_cast h₁
    have h₂' : (N : ℚ) * ((-q.num % (q.den : ℤ) : ℤ) : ℚ) < (q.den : ℚ) := by
      exact_mod_cast h₂
    constructor <;> nlinarith


/-- The rational number being tested, before taking its ceiling. -/
def scaledPartial (N : ℕ) : ℚ := (N.factorial : ℚ) * A N

/-- The modulus is the reduced denominator of the finite rational `N! A_N`. -/
def modulus (N : ℕ) : ℕ := (scaledPartial N).den

/-- Its negative reduced numerator, as a Euclidean residue modulo that denominator. -/
def residue (N : ℕ) : ℤ := -(scaledPartial N).num % (modulus N : ℤ)

/-- The modulus is positive and the chosen remainder is canonical. -/
theorem residue_bounds (N : ℕ) :
    0 ≤ residue N ∧ residue N < (modulus N : ℤ) := by
  have hd : (0 : ℤ) < (modulus N : ℤ) := by
    unfold modulus
    exact_mod_cast (scaledPartial N).den_pos
  exact ⟨Int.emod_nonneg _ (ne_of_gt hd), Int.emod_lt_of_pos _ hd⟩

/-- The same window expressed purely as strict comparisons of integers. -/
def ModularWindow (N : ℕ) : Prop :=
  (modulus N : ℤ) < ((N : ℤ) + 1) * residue N ∧
    (N : ℤ) * residue N < (modulus N : ℤ)

/-- The complement, using only exact factorials, integer arithmetic and remainder. -/
def ModularEscape (N : ℕ) : Prop :=
  ((N : ℤ) + 1) * residue N ≤ (modulus N : ℤ) ∨
    (modulus N : ℤ) ≤ (N : ℤ) * residue N

instance (N : ℕ) : Decidable (ModularWindow N) := by
  unfold ModularWindow
  infer_instance

instance (N : ℕ) : Decidable (ModularEscape N) := by
  unfold ModularEscape
  infer_instance

/-- Identification of the rational deficit with the finite modular residue. -/
theorem deficit_eq_residue_div_modulus (N : ℕ) :
    deficit N = (residue N : ℚ) / (modulus N : ℚ) := by
  exact ceil_deficit_mod (scaledPartial N)

/-- For positive indices the rational and integer formulations are equivalent. -/
theorem inWindow_iff_modularWindow (N : ℕ) (hN : 0 < N) :
    InWindow N ↔ ModularWindow N := by
  simpa only [InWindow, deficit, ModularWindow, residue, modulus, scaledPartial] using
    window_mod_iff ((N.factorial : ℚ) * A N) N hN

lemma escape_iff_modularEscape (N : ℕ) (hN : 0 < N) :
    Escapes N ↔ ModularEscape N := by
  rw [escapes_iff_not_window, inWindow_iff_modularWindow N hN]
  unfold ModularWindow ModularEscape
  rw [not_and_or, not_lt, not_lt]

/-- Exact rationality criterion with nothing but finite integer modular tests. -/
theorem rational_iff_eventually_modular_window :
    (∃ q : ℚ, series = (q : ℝ)) ↔ ∃ M : ℕ, ∀ N ≥ M, ModularWindow N := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := rational_iff_eventually_window.mp h
    refine ⟨max M 1, ?_⟩
    intro N hN
    have hm : M ≤ N := le_trans (le_max_left _ _) hN
    have hp : 0 < N := by have := le_trans (le_max_right M 1) hN; omega
    exact (inWindow_iff_modularWindow N hp).mp (hM N hm)
  · rintro ⟨M, hM⟩
    apply rational_iff_eventually_window.mpr
    refine ⟨max M 1, ?_⟩
    intro N hN
    have hm : M ≤ N := le_trans (le_max_left _ _) hN
    have hp : 0 < N := by have := le_trans (le_max_right M 1) hN; omega
    exact (inWindow_iff_modularWindow N hp).mpr (hM N hm)

/-- The exact irrationality criterion in purely integer modular form. -/
theorem irrational_iff_infinite_modular_escapes :
    Irrational series ↔ ∀ M : ℕ, ∃ N ≥ M, ModularEscape N := by
  constructor
  · intro hi M
    obtain ⟨N, hN, he⟩ := (irrational_iff_infinite_window_escapes.mp hi) (max M 1)
    have hm : M ≤ N := le_trans (le_max_left _ _) hN
    have hp : 0 < N := by have := le_trans (le_max_right M 1) hN; omega
    exact ⟨N, hm, (escape_iff_modularEscape N hp).mp he⟩
  · intro h
    apply irrational_iff_infinite_window_escapes.mpr
    intro M
    obtain ⟨N, hN, he⟩ := h (max M 1)
    have hm : M ≤ N := le_trans (le_max_left _ _) hN
    have hp : 0 < N := by have := le_trans (le_max_right M 1) hN; omega
    exact ⟨N, hm, (escape_iff_modularEscape N hp).mpr he⟩

/-- A practical one-sided sufficient criterion uses a single integer comparison. -/
theorem irrational_of_infinite_high_residues
    (h : ∀ M : ℕ, ∃ N ≥ M, (modulus N : ℤ) ≤ (N : ℤ) * residue N) :
    Irrational series := by
  apply irrational_iff_infinite_modular_escapes.mpr
  intro M
  obtain ⟨N, hN, he⟩ := h M
  exact ⟨N, hN, Or.inr he⟩

/-- Any single modular escape excludes all rational candidates of small denominator. -/
theorem modular_escape_excludes_small_denominator (N : ℕ) (hN : 3 ≤ N)
    (he : ModularEscape N) (q : ℚ) (hq : series = (q : ℝ)) : N < q.den := by
  apply escape_excludes_small_denominator N hN _ q hq
  exact (escape_iff_modularEscape N (by omega)).mpr he

/-- Small checked examples illustrate both sides of the complement. -/
theorem deficit_at_three : deficit 3 = (4 : ℚ) / 5 := by
  norm_num [deficit, A, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Nat.factorial]
theorem deficit_at_four : deficit 4 = (18 : ℚ) / 115 := by
  norm_num [deficit, A, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ, Nat.factorial]

theorem escape_at_three : ModularEscape 3 := by
  apply (escape_iff_modularEscape 3 (by norm_num)).mp
  right
  rw [deficit_at_three]
  norm_num

theorem escape_at_four : ModularEscape 4 := by
  apply (escape_iff_modularEscape 4 (by norm_num)).mp
  left
  rw [deficit_at_four]
  norm_num

/-- An example of the finite denominator-exclusion consequence. -/
theorem denominator_gt_four (q : ℚ) (hq : series = (q : ℝ)) : 4 < q.den :=
  modular_escape_excludes_small_denominator 4 (by norm_num) escape_at_four q hq

end Erdos68Window
