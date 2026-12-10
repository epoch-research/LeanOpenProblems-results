import Submission.Balanced975Reduction

/-!
# Root-count transfer for the small-divisor term in Erdős 975

This file uses `Balanced975Reduction.smallSum` and
`Balanced975Reduction.SmallDivisorAsymptotic` literally. It imports no original
conjecture. All analytic root-count inputs are explicit hypotheses.

## Main results

* `root_count_error`: the count on `0 ≤ n ≤ N` differs from
  `(N + 1) * rootCount f q / q` by at most `rootCount f q`, for `q > 0`.
* `smallSum_rootHarmonic_error`: for a polynomial with no zeros on `ℕ`, the
  error from `(N + 1) * rootHarmonic f N` is at most `2 * rootSum f N`.
* `smallDivisorAsymptotic_of_root_bounds`: a linear root-sum bound and the
  root-harmonic limit imply the existing small-divisor asymptotic.
* `rootHarmonicAsymptotic_of_meanRootCount` and
  `rootSum_bound_of_meanRootCount`: discrete partial summation supplies both
  hypotheses from convergence of `rootSum f N / N`.
* `smallDivisorAsymptotic_of_meanRootCount`: the stronger final transfer for
  any nonzero polynomial, including polynomials with integer roots.

No root-count mean or harmonic asymptotic for a general irreducible polynomial
is asserted here. Those remain explicit arithmetic inputs.

A congruence count includes zero polynomial values, whereas `Nat.divisors 0` is
empty. We keep these two counts separate, prove the exact identity away from
zeros, and account for eventually absent zeros by a fixed finite prefix.
Negative values require no exception: divisibility by a natural number is
unchanged on passing to the integer's `natAbs`.
-/

open Filter Real Polynomial Finset
open scoped Topology

namespace Root975Transfer

/-- Number of roots modulo `q`, using the representatives `0, ..., q-1`.
In particular `rootCount f 0 = 0`. -/
noncomputable def rootCount (f : ℤ[X]) (q : ℕ) : ℕ :=
  ((range q).filter (fun r : ℕ ↦ (q : ℤ) ∣ f.eval (r : ℤ))).card

/-- Number of solutions in `0 ≤ n < M`; unlike a divisor count, this includes
indices where the polynomial is zero. -/
noncomputable def rootRangeCount (f : ℤ[X]) (q M : ℕ) : ℕ :=
  ((range M).filter (fun n : ℕ ↦ (q : ℤ) ∣ f.eval (n : ℤ))).card

noncomputable def rootSum (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 N, (rootCount f q : ℝ)

noncomputable def rootHarmonic (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 N, (rootCount f q : ℝ) / q

/-- The congruence version of `smallAt`: zero values are not discarded. -/
noncomputable def congruenceSmallAt (f : ℤ[X]) (n : ℕ) : ℕ :=
  ((Icc 1 n).filter (fun q : ℕ ↦ (q : ℤ) ∣ f.eval (n : ℤ))).card

noncomputable def congruenceSmallSum (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∑ n ∈ range (N + 1), (congruenceSmallAt f n : ℝ)

@[simp] theorem rootCount_zero (f : ℤ[X]) : rootCount f 0 = 0 := by
  simp [rootCount]

@[simp] theorem rootRangeCount_self (f : ℤ[X]) (q : ℕ) :
    rootRangeCount f q q = rootCount f q := rfl

/-- Polynomial divisibility is periodic, including for negative or zero values. -/
theorem dvd_eval_periodic (f : ℤ[X]) (q : ℕ) :
    Function.Periodic (fun n : ℕ ↦ (q : ℤ) ∣ f.eval (n : ℤ)) q := by
  intro n
  apply propext
  have hdiff : (q : ℤ) ∣ f.eval ((n + q : ℕ) : ℤ) - f.eval (n : ℤ) := by
    simpa only [Nat.cast_add, add_sub_cancel_left] using
      (Polynomial.sub_dvd_eval_sub ((n + q : ℕ) : ℤ) (n : ℤ) f)
  constructor
  · intro h
    simpa only [sub_sub_cancel] using dvd_sub h hdiff
  · intro h
    simpa only [sub_add_cancel] using dvd_add hdiff h

/-- An exact count for any periodic predicate, split into full periods and
one incomplete period. -/
theorem periodic_count_eq (p : ℕ → Prop) [DecidablePred p] (q M : ℕ)
    (hp : Function.Periodic p q) :
    Nat.count p M = (M / q) * Nat.count p q + Nat.count p (M % q) := by
  have hmul : ∀ k : ℕ, Nat.count p (k * q) = k * Nat.count p q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Nat.count_add']
      have hp' : ∀ n, p (n + q) = p n := hp
      simp only [hp']
      rw [ih]
      ring
  conv_lhs => rw [← Nat.mod_add_div M q, mul_comm q (M / q)]
  rw [Nat.count_add']
  have hk : ∀ n, p (n + (M / q) * q) = p n := by simpa using hp.nat_mul (M / q)
  simp only [hk]
  rw [hmul]
  exact Nat.add_comm _ _

/-- The uniform error in counting a periodic predicate is at most the number
of successful representatives in one period, not the modulus. -/
theorem periodic_count_bounds (p : ℕ → Prop) [DecidablePred p] (q M : ℕ)
    (hq : 0 < q) (hp : Function.Periodic p q) :
    (M : ℝ) / q * Nat.count p q - Nat.count p q ≤ (Nat.count p M : ℝ) ∧
      (Nat.count p M : ℝ) ≤ (M : ℝ) / q * Nat.count p q + Nat.count p q := by
  have hlo : (M : ℝ) / q - 1 ≤ ((M / q : ℕ) : ℝ) := by
    simpa only [Nat.floor_div_eq_div] using (Nat.sub_one_lt_floor ((M : ℝ) / q)).le
  have hhi : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / q := Nat.cast_div_le
  have hrem : (Nat.count p (M % q) : ℝ) ≤ Nat.count p q := by
    exact_mod_cast (Nat.count_monotone p (Nat.mod_lt M hq).le)
  have hrem0 : (0 : ℝ) ≤ Nat.count p (M % q) := Nat.cast_nonneg _
  have hcount0 : (0 : ℝ) ≤ Nat.count p q := Nat.cast_nonneg _
  rw [periodic_count_eq p q M hp, Nat.cast_add, Nat.cast_mul]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hlo hcount0]
  · nlinarith [mul_le_mul_of_nonneg_right hhi hcount0]

/-- Uniform root-congruence count for `0 ≤ n < M`. No nonvanishing or sign
hypothesis on the polynomial is needed. -/
theorem rootRangeCount_bounds (f : ℤ[X]) (q M : ℕ) (hq : 0 < q) :
    (M : ℝ) * (rootCount f q : ℝ) / q - rootCount f q ≤
        (rootRangeCount f q M : ℝ) ∧
      (rootRangeCount f q M : ℝ) ≤
        (M : ℝ) * (rootCount f q : ℝ) / q + rootCount f q := by
  simpa only [Nat.count_eq_card_filter_range, rootCount, rootRangeCount,
    div_mul_eq_mul_div] using
    periodic_count_bounds (fun n : ℕ ↦ (q : ℤ) ∣ f.eval (n : ℤ)) q M hq
      (dvd_eval_periodic f q)

/-- The form with the inclusive cutoff `n ≤ N` requested by the transfer. -/
theorem root_count_error (f : ℤ[X]) (q N : ℕ) (hq : 0 < q) :
    |(rootRangeCount f q (N + 1) : ℝ) -
      ((N : ℝ) + 1) * (rootCount f q : ℝ) / q| ≤ rootCount f q := by
  obtain ⟨hl, hu⟩ := rootRangeCount_bounds f q (N + 1) hq
  push_cast at hl hu
  rw [abs_le]
  constructor <;> linarith

/-- This bridge uses the existing absolute-value divisor definition exactly.
It is valid for both positive and negative nonzero evaluations. -/
theorem smallAt_eq_congruenceSmallAt (f : ℤ[X]) (n : ℕ)
    (hnz : f.eval (n : ℤ) ≠ 0) :
    Balanced975Reduction.smallAt f n = congruenceSmallAt f n := by
  unfold Balanced975Reduction.smallAt congruenceSmallAt
  congr 1
  ext q
  simp only [mem_filter, Nat.mem_divisors, mem_Icc]
  have habs : (f.eval (n : ℤ)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnz
  constructor
  · rintro ⟨⟨hd, _⟩, hqn⟩
    have hq : 0 < q := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero habs)
    exact ⟨⟨hq, hqn⟩, Int.natCast_dvd.mpr hd⟩
  · rintro ⟨⟨_, hqn⟩, hd⟩
    exact ⟨⟨Int.natCast_dvd.mp hd, habs⟩, hqn⟩

@[simp] theorem congruenceSmallAt_zero (f : ℤ[X]) : congruenceSmallAt f 0 = 0 := by
  simp [congruenceSmallAt]

/-- At a zero value the congruence count is `n`, not the empty divisor count. -/
theorem congruenceSmallAt_of_eval_zero (f : ℤ[X]) (n : ℕ)
    (hz : f.eval (n : ℤ) = 0) : congruenceSmallAt f n = n := by
  simp [congruenceSmallAt, hz]

theorem smallAt_of_eval_zero (f : ℤ[X]) (n : ℕ)
    (hz : f.eval (n : ℤ) = 0) : Balanced975Reduction.smallAt f n = 0 := by
  simp [Balanced975Reduction.smallAt, hz]

/-- Exact switching of the `q ≤ n ≤ N` triangle. The removed prefix for each
`q` is one full period, hence exactly `rootCount f q`. -/
theorem congruenceSmallSum_eq_rootRange (f : ℤ[X]) (N : ℕ) :
    congruenceSmallSum f N =
      ∑ q ∈ Icc 1 N, ((rootRangeCount f q (N + 1) : ℝ) - rootCount f q) := by
  have hstrip : congruenceSmallSum f N =
      ∑ n ∈ Ico 1 (N + 1), (congruenceSmallAt f n : ℝ) := by
    rw [sum_Ico_eq_sub _ (by omega : 1 ≤ N + 1)]
    simp [congruenceSmallSum]
  rw [hstrip]
  simp_rw [congruenceSmallAt, ← sum_boole, ← Ico_add_one_right_eq_Icc]
  rw [← sum_Ico_Ico_comm]
  apply sum_congr rfl
  intro q hq
  rw [sum_Ico_eq_sub _ (by have := (mem_Ico.mp hq).2; omega : q ≤ N + 1)]
  simp only [sum_boole, rootRangeCount, rootCount]

theorem rootSum_nonneg (f : ℤ[X]) (N : ℕ) : 0 ≤ rootSum f N := by
  exact sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

theorem rootHarmonic_nonneg (f : ℤ[X]) (N : ℕ) : 0 ≤ rootHarmonic f N := by
  exact sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Explicit two-sided bounds, valid even at `N = 0` and even for the zero
polynomial. Zero evaluations have not yet been discarded here. -/
theorem congruenceSmallSum_bounds (f : ℤ[X]) (N : ℕ) :
    ((N : ℝ) + 1) * rootHarmonic f N - 2 * rootSum f N ≤ congruenceSmallSum f N ∧
      congruenceSmallSum f N ≤ ((N : ℝ) + 1) * rootHarmonic f N := by
  rw [congruenceSmallSum_eq_rootRange]
  have hlo : ((N : ℝ) + 1) * rootHarmonic f N - 2 * rootSum f N =
      ∑ q ∈ Icc 1 N, (((N : ℝ) + 1) * (rootCount f q : ℝ) / q -
        2 * (rootCount f q : ℝ)) := by
    simp only [rootHarmonic, rootSum, mul_sum, sum_sub_distrib, mul_div_assoc]
  have hhi : ((N : ℝ) + 1) * rootHarmonic f N =
      ∑ q ∈ Icc 1 N, ((N : ℝ) + 1) * (rootCount f q : ℝ) / q := by
    simp only [rootHarmonic, mul_sum, mul_div_assoc]
  constructor
  · rw [hlo]
    apply sum_le_sum
    intro q hq
    have h := (rootRangeCount_bounds f q (N + 1) (mem_Icc.mp hq).1).1
    push_cast at h
    linarith
  · rw [hhi]
    apply sum_le_sum
    intro q hq
    have h := (rootRangeCount_bounds f q (N + 1) (mem_Icc.mp hq).1).2
    push_cast at h
    linarith

theorem congruenceSmallSum_error (f : ℤ[X]) (N : ℕ) :
    |congruenceSmallSum f N - ((N : ℝ) + 1) * rootHarmonic f N| ≤
      2 * rootSum f N := by
  obtain ⟨hl, hu⟩ := congruenceSmallSum_bounds f N
  have hR := rootSum_nonneg f N
  rw [abs_le]
  constructor <;> linarith

theorem smallSum_eq_congruenceSmallSum (f : ℤ[X])
    (hnz : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0) (N : ℕ) :
    Balanced975Reduction.smallSum f N = congruenceSmallSum f N := by
  unfold Balanced975Reduction.smallSum congruenceSmallSum
  apply sum_congr rfl
  intro n _
  rw [smallAt_eq_congruenceSmallAt f n (hnz n)]

/-- The advertised `O(Σ ρ(q))` error for the *existing* small-divisor sum. -/
theorem smallSum_rootHarmonic_error (f : ℤ[X])
    (hnz : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0) (N : ℕ) :
    |Balanced975Reduction.smallSum f N - ((N : ℝ) + 1) * rootHarmonic f N| ≤
      2 * rootSum f N := by
  rw [smallSum_eq_congruenceSmallSum f hnz N]
  exact congruenceSmallSum_error f N

/-- Finitely many zero evaluations change the congruence sum by a fixed
prefix only. This includes a possible root at `n = 0`. -/
theorem smallSum_fixed_prefix (f : ℤ[X])
    (hnz : ∀ᶠ n : ℕ in atTop, f.eval (n : ℤ) ≠ 0) :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop,
      Balanced975Reduction.smallSum f N - congruenceSmallSum f N = K := by
  apply Balanced975Reduction.eventually_equal_partial_sums
  filter_upwards [hnz] with n hn
  exact congrArg (fun m : ℕ ↦ (m : ℝ)) (smallAt_eq_congruenceSmallAt f n hn)

/-- Root-count harmonic asymptotics; this is an explicit analytic input, not
an asserted theorem about arbitrary integer polynomials. -/
def RootHarmonicAsymptotic (f : ℤ[X]) (A : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ rootHarmonic f N / log (N : ℝ)) atTop (𝓝 A)

/-- A stronger possible analytic input: mean root count. -/
def MeanRootCount (f : ℤ[X]) (A : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ rootSum f N / (N : ℝ)) atTop (𝓝 A)

theorem nat_succ_ratio_tendsto_one :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / N) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp

/-- Analytic transfer for the untruncated congruence sum. An eventually
linear bound is enough; no degree, irreducibility, or sign assumption is used. -/
theorem congruenceSmallSum_asymptotic (f : ℤ[X]) (A C : ℝ)
    (hR : ∀ᶠ N : ℕ in atTop, rootSum f N ≤ C * N)
    (hH : RootHarmonicAsymptotic f A) :
    Tendsto (fun N : ℕ ↦ congruenceSmallSum f N / ((N : ℝ) * log (N : ℝ)))
      atTop (𝓝 A) := by
  have hmain : Tendsto (fun N : ℕ ↦
      (((N : ℝ) + 1) * rootHarmonic f N) / ((N : ℝ) * log (N : ℝ)))
        atTop (𝓝 A) := by
    have h := nat_succ_ratio_tendsto_one.mul hH
    simp only [one_mul] at h
    convert h using 1
    ext N
    ring
  have herr : Tendsto (fun N : ℕ ↦ (2 * C) / log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hl := hmain.sub herr
  simp only [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hmain
  · filter_upwards [hR, eventually_ge_atTop (2 : ℕ)] with N hRN hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hden : 0 < (N : ℝ) * log (N : ℝ) := mul_pos hn hlog
    have hbound := (congruenceSmallSum_bounds f N).1
    calc
      (((N : ℝ) + 1) * rootHarmonic f N) / ((N : ℝ) * log (N : ℝ)) -
          2 * C / log (N : ℝ) =
          (((N : ℝ) + 1) * rootHarmonic f N - 2 * C * N) /
            ((N : ℝ) * log (N : ℝ)) := by field_simp
      _ ≤ congruenceSmallSum f N / ((N : ℝ) * log (N : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) hden.le
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    exact div_le_div_of_nonneg_right (congruenceSmallSum_bounds f N).2 (mul_pos hn hlog).le

/-- Main transfer, allowing finitely many zero values. Every analytic input is
explicit, and the conclusion is the original reduction's exact predicate. -/
theorem smallDivisorAsymptotic_of_eventual_root_bounds (f : ℤ[X]) (A C : ℝ)
    (hnz : ∀ᶠ n : ℕ in atTop, f.eval (n : ℤ) ≠ 0)
    (hR : ∀ᶠ N : ℕ in atTop, rootSum f N ≤ C * N)
    (hH : RootHarmonicAsymptotic f A) :
    Balanced975Reduction.SmallDivisorAsymptotic f A := by
  obtain ⟨K, hK⟩ := smallSum_fixed_prefix f hnz
  have herr : Tendsto (fun N : ℕ ↦
      (Balanced975Reduction.smallSum f N - congruenceSmallSum f N) /
        ((N : ℝ) * log (N : ℝ))) atTop (𝓝 0) := by
    apply ((Balanced975Reduction.fixed_prefix_vanishes K).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
    filter_upwards [hK] with N hN
    dsimp
    rw [hN]
  have h := (congruenceSmallSum_asymptotic f A C hR hH).add herr
  simp only [add_zero] at h
  apply h.congr
  intro N
  ring

/-- Direct version with the two root-count hypotheses and no integer zeros
at natural arguments. Negative polynomial values are permitted. -/
theorem smallDivisorAsymptotic_of_root_bounds (f : ℤ[X]) (A C : ℝ)
    (hnz : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0)
    (hR : ∀ N : ℕ, rootSum f N ≤ C * N)
    (hH : RootHarmonicAsymptotic f A) :
    Balanced975Reduction.SmallDivisorAsymptotic f A :=
  smallDivisorAsymptotic_of_eventual_root_bounds f A C
    (Eventually.of_forall hnz) (Eventually.of_forall hR) hH

/-- Irreducibility of degree at least two supplies nonvanishing without any
sign assumption or algebraic-number-theory input. -/
theorem irreducible_eval_ne_zero (f : ℤ[X]) (hirr : Irreducible f)
    (hd : 2 ≤ f.natDegree) (n : ℤ) : f.eval n ≠ 0 :=
  hirr.not_isRoot_of_natDegree_ne_one (by omega)

theorem smallDivisorAsymptotic_of_irreducible_root_bounds
    (f : ℤ[X]) (hirr : Irreducible f) (hd : 2 ≤ f.natDegree) (A C : ℝ)
    (hR : ∀ N : ℕ, rootSum f N ≤ C * N)
    (hH : RootHarmonicAsymptotic f A) :
    Balanced975Reduction.SmallDivisorAsymptotic f A :=
  smallDivisorAsymptotic_of_root_bounds f A C
    (fun n ↦ irreducible_eval_ne_zero f hirr hd n) hR hH

/-- A nonzero integer polynomial has only a finite prefix of possible zero
values on the natural numbers. No eventual positivity is needed. -/
theorem eventually_eval_ne_zero (f : ℤ[X]) (hf : f ≠ 0) :
    ∀ᶠ n : ℕ in atTop, f.eval (n : ℤ) ≠ 0 := by
  obtain ⟨b, hb⟩ := f.exists_max_root hf
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℤ)).eventually
    (eventually_gt_atTop b)] with n hn
  exact fun hz ↦ (not_le_of_gt hn) (hb n hz)

/-- For the usual harmonic numbers, the real logarithm is an equivalent
normalization. Only elementary harmonic-number bounds are used. -/
theorem harmonic_div_log_tendsto :
    Tendsto (fun N : ℕ ↦ (harmonic N : ℝ) / log (N : ℝ)) atTop (𝓝 1) := by
  have herr : Tendsto (fun N : ℕ ↦ (1 : ℝ) / log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hupper := (tendsto_const_nhds (x := (1 : ℝ))).add herr
  simp only [add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hlog : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    apply (le_div_iff₀ hlog).mpr
    simpa only [one_mul, Nat.floor_natCast] using
      log_le_harmonic_floor (N : ℝ) (Nat.cast_nonneg N)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hlog : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    calc
      (harmonic N : ℝ) / log (N : ℝ) ≤ (1 + log (N : ℝ)) / log (N : ℝ) :=
        div_le_div_of_nonneg_right (harmonic_le_one_add_log N) hlog.le
      _ = 1 + 1 / log (N : ℝ) := by field_simp; ring

theorem harmonic_eq_real_sum (N : ℕ) :
    (harmonic N : ℝ) = ∑ k ∈ range N, 1 / ((k : ℝ) + 1) := by
  simp [harmonic, one_div]

/-- Logarithmic averaging preserves a convergent sequence. This elementary
weighted-Cesàro lemma uses the proved `IsLittleO.sum_range`, not a number-field
or root-distribution theorem. -/
theorem logarithmicMean_tendsto (u : ℕ → ℝ) (A : ℝ)
    (hu : Tendsto u atTop (𝓝 A)) :
    Tendsto (fun N : ℕ ↦ (∑ k ∈ range N, u k / ((k : ℝ) + 1)) / log (N : ℝ))
      atTop (𝓝 A) := by
  have hz : Tendsto (fun k ↦ u k - A) atTop (𝓝 0) := by
    simpa only [sub_self] using hu.sub (tendsto_const_nhds (x := A))
  have ho : (fun k ↦ (u k - A) * (1 / ((k : ℝ) + 1))) =o[atTop]
      (fun k ↦ 1 / ((k : ℝ) + 1)) := by
    simpa only [one_mul] using
      ((Asymptotics.isLittleO_one_iff ℝ).mpr hz).mul_isBigO
        (Asymptotics.isBigO_refl (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop)
  have hs := ho.sum_range (fun k ↦ by positivity)
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hlog : Tendsto (fun N : ℕ ↦
      (∑ k ∈ range N, 1 / ((k : ℝ) + 1)) / log (N : ℝ)) atTop (𝓝 1) := by
    simpa only [harmonic_eq_real_sum] using harmonic_div_log_tendsto
  have he := (hs.trans_isBigO
    (Asymptotics.isEquivalent_of_tendsto_one hlog).isBigO).tendsto_div_nhds_zero
  have h := he.add (hlog.const_mul A)
  simp only [zero_add, mul_one] at h
  apply h.congr
  intro N
  have hid : (∑ k ∈ range N, (u k - A) * (1 / ((k : ℝ) + 1))) +
      A * (∑ k ∈ range N, 1 / ((k : ℝ) + 1)) =
      ∑ k ∈ range N, u k / ((k : ℝ) + 1) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  calc
    _ = ((∑ k ∈ range N, (u k - A) * (1 / ((k : ℝ) + 1))) +
      A * (∑ k ∈ range N, 1 / ((k : ℝ) + 1))) / log (N : ℝ) := by ring
    _ = _ := by rw [hid]

@[simp] theorem rootSum_zero (f : ℤ[X]) : rootSum f 0 = 0 := by
  simp [rootSum]

@[simp] theorem rootHarmonic_zero (f : ℤ[X]) : rootHarmonic f 0 = 0 := by
  simp [rootHarmonic]

theorem rootSum_succ (f : ℤ[X]) (N : ℕ) :
    rootSum f (N + 1) = rootSum f N + rootCount f (N + 1) := by
  exact sum_Icc_succ_top (by omega : 1 ≤ N + 1) _

theorem rootHarmonic_succ (f : ℤ[X]) (N : ℕ) :
    rootHarmonic f (N + 1) = rootHarmonic f N +
      (rootCount f (N + 1) : ℝ) / ((N : ℝ) + 1) := by
  simpa only [rootHarmonic, Nat.cast_add, Nat.cast_one] using
    sum_Icc_succ_top (by omega : 1 ≤ N + 1)
      (fun q : ℕ ↦ (rootCount f q : ℝ) / q)

/-- Exact discrete partial summation. The `k = 0` term is literally zero;
Lean's totalized division also makes the identity true at `N = 0`. -/
theorem rootHarmonic_partial_sum (f : ℤ[X]) (N : ℕ) :
    rootHarmonic f N = rootSum f N / (N : ℝ) +
      ∑ k ∈ range N, (rootSum f k / (k : ℝ)) / ((k : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [rootHarmonic_succ, ih, rootSum_succ, sum_range_succ]
    by_cases hN : N = 0
    · simp [hN]
    · have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN
      have hn1 : (N : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring

/-- A mean root count implies the required harmonic asymptotic, with the same
constant. This is a proved analytic implication, not an assumed root mean. -/
theorem rootHarmonicAsymptotic_of_meanRootCount (f : ℤ[X]) (A : ℝ)
    (hmean : MeanRootCount f A) : RootHarmonicAsymptotic f A := by
  have hweighted := logarithmicMean_tendsto (fun k ↦ rootSum f k / (k : ℝ)) A hmean
  have hend : Tendsto (fun N : ℕ ↦ (rootSum f N / (N : ℝ)) / log (N : ℝ))
      atTop (𝓝 0) :=
    hmean.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h := hend.add hweighted
  simp only [zero_add] at h
  apply h.congr
  intro N
  rw [← add_div, ← rootHarmonic_partial_sum]

/-- Convergence of the means provides a uniform linear bound, including the
initial indices and `N = 0`. -/
theorem rootSum_bound_of_meanRootCount (f : ℤ[X]) (A : ℝ)
    (hmean : MeanRootCount f A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, rootSum f N ≤ C * N := by
  obtain ⟨C, hC⟩ := hmean.bddAbove_range
  refine ⟨C, ?_, ?_⟩
  · simpa using hC (Set.mem_range_self 0)
  · intro N
    by_cases hN : N = 0
    · simp [hN]
    · have hn : 0 < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN)
      exact (div_le_iff₀ hn).mp (hC (Set.mem_range_self N))

/-- Stronger final transfer: for every nonzero integer polynomial, a finite
mean root count alone implies the exact small-divisor asymptotic. All integer
roots (if any) and all negative values have already been accounted for. -/
theorem smallDivisorAsymptotic_of_meanRootCount (f : ℤ[X]) (hf : f ≠ 0) (A : ℝ)
    (hmean : MeanRootCount f A) :
    Balanced975Reduction.SmallDivisorAsymptotic f A := by
  obtain ⟨C, _, hC⟩ := rootSum_bound_of_meanRootCount f A hmean
  exact smallDivisorAsymptotic_of_eventual_root_bounds f A C
    (eventually_eval_ne_zero f hf) (Eventually.of_forall hC)
    (rootHarmonicAsymptotic_of_meanRootCount f A hmean)

theorem smallDivisorAsymptotic_of_irreducible_meanRootCount
    (f : ℤ[X]) (hirr : Irreducible f) (A : ℝ) (hmean : MeanRootCount f A) :
    Balanced975Reduction.SmallDivisorAsymptotic f A :=
  smallDivisorAsymptotic_of_meanRootCount f hirr.ne_zero A hmean

/-- Plug-in API for the existing degree-at-least-three reduction. This does
not assert convergence of the balanced term or of the root mean. -/
theorem source_limit_iff_balanced_of_meanRootCount
    (f : ℤ[X]) (hirr : Irreducible f) (hd : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (A r : ℝ)
    (hmean : MeanRootCount f A) :
    Tendsto (fun x : ℝ ↦ Balanced975Reduction.Erdos975Sum f x / (x * log x))
      atTop (𝓝 (2 * A + r)) ↔
    Tendsto (fun N : ℕ ↦ Balanced975Reduction.balancedSum f N /
      ((N : ℝ) * log (N : ℝ))) atTop (𝓝 r) :=
  Balanced975Reduction.source_limit_iff_balanced f hd hpos A r
    (smallDivisorAsymptotic_of_meanRootCount f hirr.ne_zero A hmean)

end Root975Transfer
