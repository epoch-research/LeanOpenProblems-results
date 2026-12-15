import Submission.LogGrowth322
import Submission.MultiPrime322

/-!
# Unconditional polylogarithmic partial result for Erdős 322

For each fixed `k ≥ 2` and each natural exponent `A`, the representation count
exceeds **every** prescribed positive multiple of `(log n)^A` infinitely often.
This is stronger than the requested existence of one positive coefficient, but
is still not a positive-power bound and does not prove the Erdős conjecture.
The proof uses Euclid, nonsingular lifting, CRT, and pigeonhole; it does not
use Dirichlet's theorem or either conjectural statement in `Submission.Spec`.
-/

open Finset
open scoped BigOperators

namespace Polylog322

/-- The product of a nonempty family of primes exceeds one. -/
theorem prime_product_gt_one {s r : ℕ} (p : Fin s → ℕ)
    (σ : ∀ i, Seed (p i) r) (hs : 0 < s) : 1 < ∏ i, p i := by
  classical
  have hprodpos : 0 < ∏ i, p i := Finset.prod_pos (fun i _ ↦ (σ i).prime.pos)
  let i₀ : Fin s := ⟨0, hs⟩
  have hdiv : p i₀ ∣ ∏ i, p i := Finset.dvd_prod_of_mem p (Finset.mem_univ i₀)
  exact lt_of_lt_of_le (σ i₀).prime.one_lt (Nat.le_of_dvd hprodpos hdiv)

/-- The exponential upper-bound base is > 1 for any positive underlying base;
it does not require that base to be prime. -/
theorem exponential_base_gt_one {r D : ℕ} (hD : 0 < D) :
    1 < LogGrowth322.exponentialBase r D := by
  have hpow : 0 < (2 : ℕ) ^ (r + 2) *
      D ^ ((r + 2) ^ 2 * LogGrowth322.layerMultiplier r D) :=
    Nat.mul_pos (pow_pos (by omega) _) (pow_pos hD _)
  unfold LogGrowth322.exponentialBase
  calc
    1 < r + 2 := by omega
    _ ≤ (r + 2) * ((2 : ℕ) ^ (r + 2) *
        D ^ ((r + 2) ^ 2 * LogGrowth322.layerMultiplier r D)) :=
      Nat.le_mul_of_pos_right _ hpow
    _ = (r + 2) * 2 ^ (r + 2) *
        D ^ ((r + 2) ^ 2 * LogGrowth322.layerMultiplier r D) := by ring

/-- For `s` fixed distinct seeded primes and any `m≥1`, there is an `n≥m`
with at least `m^s` representations and `n` bounded by a fixed base to the
`m`th power. This is the quantitative form used for the logarithmic result. -/
theorem multiprime_quantitative_growth {s : ℕ} (p : Fin s → ℕ) (r m : ℕ)
    (σ : ∀ i, Seed (p i) r) (hp : Function.Injective p) (hs : 0 < s) (hm : 1 ≤ m) :
    ∃ n : ℕ, m ≤ n ∧
      (∏ i, p i) ^ ((r + 2) * (LogGrowth322.layerMultiplier r (∏ i, p i) * m)) ≤ n ∧
      n ≤ (LogGrowth322.exponentialBase r (∏ i, p i)) ^ m ∧
      m ^ s ≤ Erdos322.representationCount (r + 2) n := by
  classical
  let D := ∏ i, p i
  let C := LogGrowth322.layerMultiplier r D
  have hDgt : 1 < D := prime_product_gt_one p σ hs
  have hDpos : 0 < D := by omega
  have hC : 1 ≤ C := by dsimp [C, LogGrowth322.layerMultiplier]; omega
  have hCpos : 0 < C := by omega
  have hmpos : 0 < m := by omega
  have hmsp : 0 < m ^ s := pow_pos hmpos _
  have htpos : 0 < C * m := Nat.mul_pos hCpos hmpos
  have hcpow : C ≤ C ^ s := Nat.le_self_pow (by omega) C
  have ht : C * ((m ^ s - 1) + 1) ≤ (C * m) ^ s := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m ^ s), mul_pow]
    exact Nat.mul_le_mul_right (m ^ s) hcpow
  have ht' : ((r + 2) * 2 ^ (r + 2) * (∏ i, p i) ^ (r + 1) + 1) *
      ((m ^ s - 1) + 1) ≤ (C * m) ^ s := by
    simpa only [C, D, LogGrowth322.layerMultiplier] using ht
  obtain ⟨n, hn_lower, hn_upper, hcount⟩ :=
    multiprime_pigeonhole_bound p r (C * m) (m ^ s - 1) σ hp htpos ht'
  have hexp : m ≤ (r + 2) * (C * m) := by
    calc
      m = 1 * (1 * m) := by simp
      _ ≤ (r + 2) * (C * m) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right m hC)
  have hm_pow : m ≤ D ^ ((r + 2) * (C * m)) :=
    (Nat.le_of_lt (Nat.lt_pow_self hDgt)).trans (Nat.pow_le_pow_right hDpos hexp)
  have hexp_eq : ((r + 2) * (C * m)) * (r + 2) = ((r + 2) ^ 2 * C) * m := by ring
  have hfactor : (r + 2) * 2 ^ (r + 2) ≤ ((r + 2) * 2 ^ (r + 2)) ^ m :=
    Nat.le_self_pow (by omega) _
  have hnA : n ≤ (LogGrowth322.exponentialBase r D) ^ m := by
    calc
      n ≤ (r + 2) * (2 * D ^ ((r + 2) * (C * m))) ^ (r + 2) := hn_upper
      _ = ((r + 2) * 2 ^ (r + 2)) * (D ^ ((r + 2) ^ 2 * C)) ^ m := by
        rw [mul_pow, ← pow_mul, hexp_eq, pow_mul]
        ring
      _ ≤ ((r + 2) * 2 ^ (r + 2)) ^ m * (D ^ ((r + 2) ^ 2 * C)) ^ m :=
        Nat.mul_le_mul_right _ hfactor
      _ = (LogGrowth322.exponentialBase r D) ^ m := by
        simp only [LogGrowth322.exponentialBase, C, mul_pow]
  refine ⟨n, hm_pow.trans hn_lower, hn_lower, hnA, ?_⟩
  omega

/-- An unconditional global quantitative form. For every `s≥1`, there is
one fixed `E>1` so that for each `m≥1`, some `m≤n≤E^m` has at least
`m^s` ordered positive representations. -/
theorem quantitative_growth (k s : ℕ) (hk : 2 ≤ k) (hs : 0 < s) :
    ∃ E : ℕ, 1 < E ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ n : ℕ, m ≤ n ∧ n ≤ E ^ m ∧ m ^ s ≤ Erdos322.representationCount k n := by
  let r := k - 2
  have hkr : k = r + 2 := by dsimp [r]; omega
  obtain ⟨p, σ, hp⟩ := exists_seed_family r s
  let D := ∏ i, p i
  have hDpos : 0 < D := by
    have h := prime_product_gt_one p σ hs
    omega
  refine ⟨LogGrowth322.exponentialBase r D, exponential_base_gt_one hDpos, ?_⟩
  intro m hm
  obtain ⟨n, hmn, _, hnE, hcount⟩ := multiprime_quantitative_growth p r m σ hp hs hm
  exact ⟨n, hmn, hnE, by simpa only [hkr] using hcount⟩

/-- For every fixed `k≥2`, natural `A`, and **every** positive coefficient
`c`, the inequality `c * (log n)^A < representationCount k n` holds for
infinitely many `n`. The proof uses `A+1` independent primes. -/
theorem polylog_growth_every_coefficient (k A : ℕ) (hk : 2 ≤ k) (c : ℝ) (hc : 0 < c) :
    {n : ℕ | c * (Real.log (n : ℝ)) ^ A <
      (Erdos322.representationCount k n : ℝ)}.Infinite := by
  obtain ⟨E, _, hquant⟩ := quantitative_growth k (A + 1) hk (by omega)
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨m, hm⟩ := exists_nat_gt (max (N : ℝ) (c * (Real.log (E : ℝ)) ^ A))
  have hmNreal : (N : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hmN : N < m := by exact_mod_cast hmNreal
  have hmone : 1 ≤ m := by omega
  have hmpos : 0 < (m : ℝ) := by
    have h : 0 < m := by omega
    exact_mod_cast h
  have hmcoef : c * (Real.log (E : ℝ)) ^ A < (m : ℝ) :=
    (le_max_right _ _).trans_lt hm
  obtain ⟨n, hmn, hnE, hcount⟩ := hquant m hmone
  have hnone : 1 ≤ (n : ℝ) := by
    have h : 1 ≤ n := hmone.trans hmn
    exact_mod_cast h
  have hnpos : 0 < (n : ℝ) := by linarith
  have hnEreal : (n : ℝ) ≤ (E : ℝ) ^ m := by exact_mod_cast hnE
  have hlog : Real.log (n : ℝ) ≤ (m : ℝ) * Real.log (E : ℝ) :=
    (Real.log_le_log hnpos hnEreal).trans_eq (Real.log_pow _ _)
  have hlognonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnone
  have hpow : (Real.log (n : ℝ)) ^ A ≤ ((m : ℝ) * Real.log (E : ℝ)) ^ A :=
    pow_le_pow_left₀ hlognonneg hlog A
  have hprod : (c * (Real.log (E : ℝ)) ^ A) * (m : ℝ) ^ A <
      (m : ℝ) * (m : ℝ) ^ A :=
    mul_lt_mul_of_pos_right hmcoef (pow_pos hmpos A)
  have hcountreal : (m : ℝ) ^ (A + 1) ≤
      (Erdos322.representationCount k n : ℝ) := by exact_mod_cast hcount
  refine ⟨n, ?_, lt_of_lt_of_le hmN hmn⟩
  calc
    c * (Real.log (n : ℝ)) ^ A ≤ c * ((m : ℝ) * Real.log (E : ℝ)) ^ A :=
      mul_le_mul_of_nonneg_left hpow hc.le
    _ = (c * (Real.log (E : ℝ)) ^ A) * (m : ℝ) ^ A := by rw [mul_pow]; ring
    _ < (m : ℝ) * (m : ℝ) ^ A := hprod
    _ = (m : ℝ) ^ (A + 1) := by rw [pow_succ]; ring
    _ ≤ (Erdos322.representationCount k n : ℝ) := hcountreal

/-- Requested existential-coefficient statement, in fact valid also for `A=0`. -/
theorem polylog_growth (k A : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      {n : ℕ | c * (Real.log (n : ℝ)) ^ A <
        (Erdos322.representationCount k n : ℝ)}.Infinite :=
  ⟨1, zero_lt_one, polylog_growth_every_coefficient k A hk 1 zero_lt_one⟩

/-- Fully quantified unconditional polylogarithmic partial result. -/
theorem all_exponents_polylog_growth :
    ∀ k : ℕ, 3 ≤ k → ∀ A : ℕ, ∃ c > (0 : ℝ),
      {n : ℕ | c * (Real.log (n : ℝ)) ^ A <
        (Erdos322.representationCount k n : ℝ)}.Infinite :=
  fun k hk A ↦ polylog_growth k A (by omega)

end Polylog322
