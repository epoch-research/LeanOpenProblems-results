import Submission.Erdos30Lower
import Submission.Erdos30Asymptotic
import Mathlib.NumberTheory.Bertrand

/-!
# A uniform unconditional lower density for Erdős problem 30

Here `h N` is the maximum cardinality of a Sidon subset of `[1,N]`.
The proof combines the square-cut Ruzsa construction, cyclic arc averaging,
and Bertrand's postulate.  `Erdos30Asymptotic` supplies the upper boundedness
needed for the real-valued liminf; the lower estimates themselves use only
`Erdos30Lower` and Bertrand.  This file does not import the conjecture module.
-/

namespace Erdos30Density

open Filter
open scoped Topology

/-- Maximum cardinality of a Sidon subset of the interval `[1,N]`. -/
noncomputable abbrev h (N : ℕ) : ℕ := Erdos30Partial.htest N

/-- The largest prime `p` below a natural cutoff `m ≥ 2`, and the next
prime `q`, satisfy `m < q < 2p`.  Strictness at `2p` uses compositeness. -/
theorem exists_neighboring_primes (m : ℕ) (hm : 2 ≤ m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ m ∧ m < q ∧ q < 2 * p ∧
      (∀ t : ℕ, t.Prime → t ≤ m → t ≤ p) ∧
      (∀ t : ℕ, t.Prime → p < t → q ≤ t) := by
  let p := Nat.findGreatest Nat.Prime m
  have hp : p.Prime := Nat.findGreatest_spec hm Nat.prime_two
  have hpm : p ≤ m := Nat.findGreatest_le m
  obtain ⟨b, hb, hpb, hb2p⟩ := Nat.bertrand p hp.ne_zero
  have hex : ∃ t : ℕ, p < t ∧ t.Prime := ⟨b, hpb, hb⟩
  let q := Nat.find hex
  have hqspec : p < q ∧ q.Prime := Nat.find_spec hex
  have hqb : q ≤ b := Nat.find_min' hex ⟨hpb, hb⟩
  have hmq : m < q := by
    by_contra hnq
    have hqm : q ≤ m := Nat.le_of_not_gt hnq
    have hqp : q ≤ p := Nat.le_findGreatest hqm hqspec.2
    omega
  have hbne : b ≠ 2 * p := by
    intro heq
    have hc : Nat.Prime (2 * p) := heq ▸ hb
    exact (Nat.not_prime_mul (by decide) hp.ne_one) hc
  refine ⟨p, q, hp, hqspec.2, hpm, hmq, ?_, ?_, ?_⟩
  · omega
  · intro t ht htm
    exact Nat.le_findGreatest htm ht
  · intro t ht hpt
    exact Nat.find_min' hex ⟨hpt, ht⟩

/-- For `N ≥ 4`, the largest prime `p ≤ √N` and the next prime `q`
really bracket `√N`, with `q < 2p`. -/
theorem exists_neighboring_primes_around_sqrt {N : ℕ} (hN : 4 ≤ N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      (p : ℝ) ≤ Real.sqrt (N : ℝ) ∧ Real.sqrt (N : ℝ) < (q : ℝ) ∧
      q < 2 * p ∧
      (∀ t : ℕ, t.Prime → (t : ℝ) ≤ Real.sqrt (N : ℝ) → t ≤ p) ∧
      (∀ t : ℕ, t.Prime → p < t → q ≤ t) := by
  have hm : 2 ≤ Nat.sqrt N := (Nat.le_sqrt').2 (by omega)
  obtain ⟨p, q, hp, hq, hp_m, hmq, hq2p, hmax, hmin⟩ :=
    exists_neighboring_primes (Nat.sqrt N) hm
  have hpR : (p : ℝ) ≤ Real.sqrt (N : ℝ) := by
    exact (Nat.cast_le.mpr hp_m).trans Real.nat_sqrt_le_real_sqrt
  have hmqR : (Nat.sqrt N : ℝ) + 1 ≤ (q : ℝ) := by
    have hh : Nat.sqrt N + 1 ≤ q := by omega
    exact_mod_cast hh
  have hqR : Real.sqrt (N : ℝ) < (q : ℝ) :=
    Real.real_sqrt_lt_nat_sqrt_succ.trans_le hmqR
  refine ⟨p, q, hp, hq, hpR, hqR, hq2p, ?_, hmin⟩
  intro t ht htR
  have htltR : (t : ℝ) < (Nat.sqrt N : ℝ) + 1 :=
    htR.trans_lt Real.real_sqrt_lt_nat_sqrt_succ
  have htlt : t < Nat.sqrt N + 1 := by exact_mod_cast htltR
  exact hmax t ht (by omega)

/-- For positive `N`, there are primes `p ≤ ⌊√N⌋+1 < q < 2p`.
The extra `+1` exploits the square-cut Ruzsa construction and makes the
whole interval `[1,N]` short enough for the arc bound for `q`. -/
theorem exists_sqrt_bracketing_primes {N : ℕ} (hN : 0 < N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ Nat.sqrt N + 1 ∧
      Nat.sqrt N + 1 < q ∧ q < 2 * p := by
  have hs : 1 ≤ Nat.sqrt N := (Nat.le_sqrt').2 (by omega)
  have hm : 2 ≤ Nat.sqrt N + 1 := by omega
  obtain ⟨p, q, hp, hq, hpm, hmq, hq2p, _, _⟩ :=
    exists_neighboring_primes (Nat.sqrt N + 1) hm
  exact ⟨p, q, hp, hq, hpm, hmq, hq2p⟩

/-- Arc averaging remains effective all the way up to a prime square.
The extra `1` in the right-hand factor handles the short interval between
the full cyclic Ruzsa ruler length and the prime square. -/
theorem prime_arc_lower_below_square {N q : ℕ} (hq : q.Prime) (hNq : N < q ^ 2) :
    N + 1 ≤ q * (h N + 1) := by
  by_cases hshort : N ≤ (q - 1) * q
  · have hc : N ≤ q * h N := Erdos30Partial.ruzsa_arc_lower hq hshort
    calc
      N + 1 ≤ N + q := Nat.add_le_add_left hq.pos N
      _ ≤ q * h N + q := Nat.add_le_add_right hc q
      _ = q * (h N + 1) := by ring
  · have hsle : (q - 1) ^ 2 ≤ (q - 1) * q := by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (Nat.sub_le q 1)
    have hsq : (q - 1) ^ 2 ≤ N := hsle.trans (Nat.le_of_not_ge hshort)
    have hc : q - 1 ≤ h N :=
      (Erdos30Partial.ruzsa_square_lower_bound hq).trans
        (Erdos30Partial.htest_monotone hsq)
    have hqh : q ≤ h N + 1 := by
      have := hq.two_le
      omega
    calc
      N + 1 ≤ q ^ 2 := by omega
      _ = q * q := pow_two _
      _ ≤ q * (h N + 1) := Nat.mul_le_mul_left _ hqh

/-- Two bracketing primes supply both a multiplicative arc estimate and the
usual prime-gap estimate.  The first prime is below `√N`, while the second
is strictly above it; no hypothesis about their being consecutive is needed. -/
theorem real_two_prime_density_transfer {N p q : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (hbelow : (p : ℝ) ≤ Real.sqrt (N : ℝ))
    (habove : Real.sqrt (N : ℝ) < (q : ℝ)) :
    (p : ℝ) - 1 ≤ (h N : ℝ) ∧
    ((N : ℝ) + 1) / (q : ℝ) - 1 ≤ (h N : ℝ) ∧
    Real.sqrt (N : ℝ) - (h N : ℝ) ≤ ((q : ℝ) - p) / 2 + 1 := by
  have hl := Erdos30Partial.real_lower_from_prime_below hp hbelow
  have hu := Erdos30Partial.real_lower_from_prime_above hq habove.le
  have hNq : N < q ^ 2 := by
    have hs : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg N)
    have hn : (N : ℝ) < (q : ℝ) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (N : ℝ), Nat.cast_nonneg (α := ℝ) q]
    exact_mod_cast hn
  have hc : (N : ℝ) + 1 ≤ (q : ℝ) * ((h N : ℝ) + 1) := by
    exact_mod_cast prime_arc_lower_below_square hq hNq
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hdiv : ((N : ℝ) + 1) / (q : ℝ) ≤ (h N : ℝ) + 1 :=
    (div_le_iff₀ hqpos).2 (by nlinarith [hc])
  refine ⟨hl, ?_, ?_⟩ <;> linarith

/-- An all-size exact integer lower bound.  In particular this gives the
leading constant `1/√2` with an explicit additive error. -/
theorem exact_uniform_lower (N : ℕ) :
    N ≤ h N * (2 * h N + 1) := by
  by_cases hN : 0 < N
  · obtain ⟨p, q, hp, hq, hpbound, hqbound, hq2p⟩ :=
      exists_sqrt_bracketing_primes hN
    have hpsqrt : p - 1 ≤ Nat.sqrt N := by omega
    have hpsq : (p - 1) ^ 2 ≤ N := Nat.le_sqrt'.1 hpsqrt
    have hpcard : p - 1 ≤ h N :=
      (Erdos30Partial.ruzsa_square_lower_bound hp).trans
        (Erdos30Partial.htest_monotone hpsq)
    have hqsqrt : Nat.sqrt N < q - 1 := by omega
    have hNsq : N < (q - 1) ^ 2 := Nat.sqrt_lt'.1 hqsqrt
    have hNarc : N ≤ (q - 1) * q := by
      calc
        N ≤ (q - 1) ^ 2 := hNsq.le
        _ = (q - 1) * (q - 1) := pow_two _
        _ ≤ (q - 1) * q := Nat.mul_le_mul_left _ (Nat.sub_le q 1)
    have hqcard : q ≤ 2 * h N + 1 := by
      have := hp.two_le
      omega
    calc
      N ≤ q * h N := Erdos30Partial.ruzsa_arc_lower hq hNarc
      _ ≤ (2 * h N + 1) * h N := Nat.mul_le_mul_right _ hqcard
      _ = h N * (2 * h N + 1) := Nat.mul_comm _ _
  · have hzero : N = 0 := Nat.eq_zero_of_not_pos hN
    simp [hzero]

/-- The exact integer bound, solved for `h N` over the reals. -/
theorem exact_real_lower (N : ℕ) :
    (Real.sqrt (8 * (N : ℝ) + 1) - 1) / 4 ≤ (h N : ℝ) := by
  have hcast : (N : ℝ) ≤ (h N : ℝ) * (2 * (h N : ℝ) + 1) := by
    exact_mod_cast exact_uniform_lower N
  have hs : 8 * (N : ℝ) + 1 ≤ (4 * (h N : ℝ) + 1) ^ 2 := by nlinarith
  have hr := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (show 0 ≤ 4 * (h N : ℝ) + 1 by positivity)] at hr
  linarith

/-- A simpler uniform corollary: `h(N) ≥ √N/√2 - 1/4`. -/
theorem real_sqrt_lower (N : ℕ) :
    Real.sqrt (N : ℝ) / Real.sqrt 2 - 1 / 4 ≤ (h N : ℝ) := by
  have hcast : (N : ℝ) ≤ (h N : ℝ) * (2 * (h N : ℝ) + 1) := by
    exact_mod_cast exact_uniform_lower N
  have hs : (N : ℝ) ≤ 2 * ((h N : ℝ) + 1 / 4) ^ 2 := by nlinarith
  have hr := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num),
    Real.sqrt_sq (show 0 ≤ (h N : ℝ) + 1 / 4 by positivity)] at hr
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hh : Real.sqrt (N : ℝ) / Real.sqrt 2 ≤ (h N : ℝ) + 1 / 4 :=
    (div_le_iff₀ hs2).2 (by nlinarith [hr])
  linarith

/-- The normalized Sidon maximum (defined to be zero at `N = 0`). -/
noncomputable def ratio (N : ℕ) : ℝ := (h N : ℝ) / Real.sqrt (N : ℝ)

/-- The normalized bound, with its explicit finite-`N` error term. -/
theorem ratio_lower_pointwise {N : ℕ} (hN : 0 < N) :
    1 / Real.sqrt 2 - 1 / (4 * Real.sqrt (N : ℝ)) ≤ ratio N := by
  have hrootpos : 0 < Real.sqrt (N : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hb := div_le_div_of_nonneg_right (real_sqrt_lower N) hrootpos.le
  have heq : (Real.sqrt (N : ℝ) / Real.sqrt 2 - 1 / 4) /
      Real.sqrt (N : ℝ) = 1 / Real.sqrt 2 - 1 / (4 * Real.sqrt (N : ℝ)) := by
    field_simp [hrootpos.ne']
  rw [heq] at hb
  exact hb

/-- A concrete sufficient threshold for any prescribed error `ε > 0`. -/
theorem ratio_lower_of_threshold (ε : ℝ) (hε : 0 < ε) {N : ℕ}
    (hlarge : (1 / (4 * ε)) ^ 2 ≤ (N : ℝ)) :
    1 / Real.sqrt 2 - ε ≤ ratio N := by
  have hs0 : (0 : ℝ) < (1 / (4 * ε)) ^ 2 := by positivity
  have hNpos : 0 < N := by exact_mod_cast hs0.trans_le hlarge
  have hrootpos : 0 < Real.sqrt (N : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNpos)
  have hroot : 1 / (4 * ε) ≤ Real.sqrt (N : ℝ) :=
    Real.le_sqrt_of_sq_le hlarge
  have hmul : 1 ≤ 4 * ε * Real.sqrt (N : ℝ) := by
    have hh := (div_le_iff₀ (show (0 : ℝ) < 4 * ε by positivity)).mp hroot
    nlinarith
  have herr : 1 / (4 * Real.sqrt (N : ℝ)) ≤ ε :=
    (div_le_iff₀ (show (0 : ℝ) < 4 * Real.sqrt (N : ℝ) by positivity)).2
      (by nlinarith [hmul])
  linarith [ratio_lower_pointwise hNpos]

/-- Every constant below `1/√2` is an eventual lower bound for the ratio. -/
theorem eventually_ratio_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1 / Real.sqrt 2 - ε ≤ ratio N := by
  have htop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually (eventually_ge_atTop ((1 / (4 * ε)) ^ 2))] with N hN
  exact ratio_lower_of_threshold ε hε hN

/-- A threshold formulation of the asymptotic lower density. -/
theorem ratio_lower_eventually_explicit (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 / Real.sqrt 2 - ε ≤ ratio N :=
  eventually_atTop.mp (eventually_ratio_lower ε hε)

/-- The unconditional lower limit of `h(N)/√N` is at least `1/√2`. -/
theorem one_div_sqrt_two_le_liminf_ratio :
    1 / Real.sqrt 2 ≤ liminf ratio atTop := by
  have hcob : IsCoboundedUnder (· ≥ ·) atTop ratio := by
    exact Erdos30Asymptotic.ratio_isBoundedUnder.isCoboundedUnder_flip
  apply le_of_forall_lt
  intro a ha
  let ε : ℝ := (1 / Real.sqrt 2 - a) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hlim := le_liminf_of_le hcob (eventually_ratio_lower ε hε)
  dsimp [ε] at hlim
  linarith

/-- The same liminf statement with the ratio written explicitly. -/
theorem one_div_sqrt_two_le_liminf_h_div_sqrt :
    1 / Real.sqrt 2 ≤
      liminf (fun N : ℕ => (h N : ℝ) / Real.sqrt (N : ℝ)) atTop :=
  one_div_sqrt_two_le_liminf_ratio

end Erdos30Density
