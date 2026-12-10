import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries

/-!
# Local-to-global convergence for real multiplicative coefficients

The main arithmetic-function API is
* `summable_norm_div_of_summable_prime_totals`;
* `tsum_div_pos_of_summable_prime_totals`;
* `summable_norm_div_of_quadratic_local_bound`;
* `tsum_div_pos_of_quadratic_local_bound` (finite exceptional set).

The hypotheses use the positive exponents `k + 1`. No global convergence is
assumed: the proof first bounds sums over `range N` using the locally convergent
Euler expansion on `N`-smooth numbers. The bound is the exponential of the sum
of the prime-local norm totals. Only after this argument is the usual signed
Euler product used.

This module depends only on Mathlib, not on any number field or root-count
construction.
-/

open scoped BigOperators
open Finset

namespace RootMean975
namespace LocalToGlobal

/-- The local-to-global convergence criterion for an ordinary multiplicative
function. The exceptional value at zero must vanish, and multiplicativity here
means multiplicativity on coprime arguments. -/
theorem summable_norm_of_summable_prime_totals {f : ℕ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n)
    (hlocal : ∀ p : ℕ, p.Prime → Summable (fun k : ℕ => ‖f (p ^ (k + 1))‖))
    (hprimes : Summable (fun p : Nat.Primes => ∑' k : ℕ, ‖f ((p : ℕ) ^ (k + 1))‖)) :
    Summable (fun n : ℕ => ‖f n‖) := by
  classical
  let a : ℕ → ℝ := fun n => ‖f n‖
  let A : ℕ → ℝ := fun p => ∑' k : ℕ, a (p ^ (k + 1))
  have ha (n : ℕ) : 0 ≤ a n := norm_nonneg _
  have hA (p : ℕ) : 0 ≤ A p := tsum_nonneg (fun _ => ha _)
  have hprimesA : Summable (fun p : Nat.Primes => A p) := hprimes
  have hfull {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => a (p ^ k)) :=
    (summable_nat_add_iff 1).mp (hlocal p hp)
  have hfactor {p : ℕ} (hp : p.Prime) : (∑' k : ℕ, a (p ^ k)) = 1 + A p := by
    rw [(hfull hp).tsum_eq_zero_add]
    simp [a, A, hf1]
  apply summable_of_sum_range_le (c := Real.exp (∑' p : Nat.Primes, A p)) ha
  intro N
  have hfinite := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := a) (by simp [a, hf1])
    (fun {m n} hmn => by simp only [a, hmul hmn, norm_mul])
    (fun {p} hp => by simpa only [a, norm_norm] using hfull hp) N).2
  have hi := (hasSum_subtype_iff_indicator (f := a) (s := N.smoothNumbers)).mp hfinite
  have hprime_sum : (∑ p ∈ N.primesBelow, A p) ≤ ∑' p : Nat.Primes, A p := by
    rw [← Finset.sum_subtype_of_mem A (p := Nat.Prime)
      (fun p hp => (Nat.mem_primesBelow.mp hp).2)]
    exact hprimesA.sum_le_tsum (ι := Nat.Primes) (N.primesBelow.subtype Nat.Prime) (fun p _ => hA p)
  calc
    (∑ n ∈ range N, a n) = ∑ n ∈ range N, (N.smoothNumbers).indicator a n := by
      apply sum_congr rfl
      intro n hn
      by_cases hn0 : n = 0
      · simp [hn0, a, hf0, Set.indicator_apply]
      · exact (Set.indicator_of_mem
          (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hn0) (mem_range.mp hn)) a).symm
    _ ≤ ∑' n : ℕ, (N.smoothNumbers).indicator a n :=
      hi.summable.sum_le_tsum _ (fun n _ => Set.indicator_nonneg (fun m _ => ha m) n)
    _ = ∏ p ∈ N.primesBelow, ∑' k : ℕ, a (p ^ k) := hi.tsum_eq
    _ = ∏ p ∈ N.primesBelow, (1 + A p) :=
      prod_congr rfl (fun p hp => hfactor (Nat.mem_primesBelow.mp hp).2)
    _ ≤ Real.exp (∑ p ∈ N.primesBelow, A p) := Real.prod_one_add_le_exp_sum _ hA
    _ ≤ Real.exp (∑' p : Nat.Primes, A p) := Real.exp_le_exp.mpr hprime_sum

/-- Positive local factors give a strictly positive global sum. The logarithms
are summable because the deviations of the factors from one are norm-bounded
by the summable prime-local totals. -/
theorem tsum_pos_of_summable_prime_totals {f : ℕ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n)
    (hlocal : ∀ p : ℕ, p.Prime → Summable (fun k : ℕ => ‖f (p ^ (k + 1))‖))
    (hprimes : Summable (fun p : Nat.Primes => ∑' k : ℕ, ‖f ((p : ℕ) ^ (k + 1))‖))
    (hpositive : ∀ p : ℕ, p.Prime → 0 < ∑' k : ℕ, f (p ^ k)) :
    0 < ∑' n : ℕ, f n := by
  have hglobal := summable_norm_of_summable_prime_totals hf0 hf1 hmul hlocal hprimes
  let b : Nat.Primes → ℝ := fun p => ∑' k : ℕ, f ((p : ℕ) ^ (k + 1))
  have hb : Summable b := hprimes.of_norm_bounded
    (fun p => norm_tsum_le_tsum_norm (hlocal p p.property))
  have hfactor (p : Nat.Primes) : (∑' k : ℕ, f ((p : ℕ) ^ k)) = 1 + b p := by
    have hfull : Summable (fun k : ℕ => f ((p : ℕ) ^ k)) :=
      (summable_nat_add_iff 1).mp (hlocal p p.property).of_norm
    rw [hfull.tsum_eq_zero_add]
    simp [b, hf1]
  have hpos (p : Nat.Primes) : 0 < 1 + b p := by
    rw [← hfactor p]
    exact hpositive p p.property
  have hprod : HasProd (fun p : Nat.Primes => 1 + b p) (∑' n : ℕ, f n) :=
    (EulerProduct.eulerProduct_hasProd hf1 hmul hglobal hf0).congr_fun
      (fun p => (hfactor p).symm)
  have hlog := Real.hasProd_of_hasSum_log hpos
    (Real.summable_log_one_add_of_summable hb).hasSum
  rw [hprod.unique hlog]
  exact Real.exp_pos _

/-- A nonnegative function on primes is summable if, outside an arbitrary finite
set of natural numbers, it is bounded by `C / p²`. The finite set need not itself
consist only of primes. -/
theorem summable_primes_of_quadratic_bound {a : ℕ → ℝ}
    (S : Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ p : ℕ, p.Prime → 0 ≤ a p)
    (hbound : ∀ p : ℕ, p.Prime → p ∉ S → a p ≤ C / (p : ℝ) ^ 2) :
    Summable (fun p : Nat.Primes => a p) := by
  have hquad : Summable (fun n : ℕ => C / (n : ℝ) ^ 2) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left C
  have hquadPrime : Summable (fun p : Nat.Primes => ‖C / (p : ℝ) ^ 2‖) :=
    (hquad.comp_injective Nat.Primes.coe_nat_injective).norm
  have hbad : {p : Nat.Primes | (p : ℕ) ∈ S}.Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn S.finite_toSet
  apply hquadPrime.of_norm_bounded_eventually
  filter_upwards [hbad.eventually_cofinite_notMem] with p hp
  rw [Real.norm_of_nonneg (ha p p.property),
    Real.norm_of_nonneg (div_nonneg hC (sq_nonneg _))]
  exact hbound p p.property hp

end LocalToGlobal

/-- Absolute convergence of `∑ h(n)/n` from local absolute convergence and
summability over primes of the positive-exponent local norm totals. -/
theorem summable_norm_div_of_summable_prime_totals {h : ArithmeticFunction ℝ}
    (hmul : h.IsMultiplicative)
    (hlocal : ∀ p : ℕ, p.Prime →
      Summable (fun k : ℕ => ‖h (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖))
    (hprimes : Summable (fun p : Nat.Primes =>
      ∑' k : ℕ, ‖h ((p : ℕ) ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖)) :
    Summable (fun n : ℕ => ‖h n / (n : ℝ)‖) := by
  apply LocalToGlobal.summable_norm_of_summable_prime_totals
    (f := fun n => h n / (n : ℝ))
  · simp
  · simp [hmul.map_one]
  · intro m n hmn
    rw [hmul.map_mul_of_coprime hmn, Nat.cast_mul, div_mul_div_comm]
  · simpa only [Nat.cast_pow] using hlocal
  · simpa only [Nat.cast_pow] using hprimes

/-- The signed Euler product, with global absolute convergence established from
local input rather than required as an assumption. -/
theorem eulerProduct_div_of_summable_prime_totals {h : ArithmeticFunction ℝ}
    (hmul : h.IsMultiplicative)
    (hlocal : ∀ p : ℕ, p.Prime →
      Summable (fun k : ℕ => ‖h (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖))
    (hprimes : Summable (fun p : Nat.Primes =>
      ∑' k : ℕ, ‖h ((p : ℕ) ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖)) :
    HasProd (fun p : Nat.Primes => ∑' k : ℕ, h ((p : ℕ) ^ k) / (p : ℝ) ^ k)
      (∑' n : ℕ, h n / (n : ℝ)) := by
  have hglobal := summable_norm_div_of_summable_prime_totals hmul hlocal hprimes
  have hf1 : (fun n : ℕ => h n / (n : ℝ)) 1 = 1 := by simp [hmul.map_one]
  have hf0 : (fun n : ℕ => h n / (n : ℝ)) 0 = 0 := by simp
  have hf_mul {m n : ℕ} (hmn : m.Coprime n) :
      h (m * n) / ((m * n : ℕ) : ℝ) = (h m / (m : ℝ)) * (h n / (n : ℝ)) := by
    rw [hmul.map_mul_of_coprime hmn, Nat.cast_mul, div_mul_div_comm]
  simpa only [Nat.cast_pow] using
    EulerProduct.eulerProduct_hasProd (f := fun n => h n / (n : ℝ)) hf1 hf_mul hglobal hf0

/-- If all signed local Euler factors are positive, the globally convergent
series `∑ h(n)/n` has strictly positive sum. -/
theorem tsum_div_pos_of_summable_prime_totals {h : ArithmeticFunction ℝ}
    (hmul : h.IsMultiplicative)
    (hlocal : ∀ p : ℕ, p.Prime →
      Summable (fun k : ℕ => ‖h (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖))
    (hprimes : Summable (fun p : Nat.Primes =>
      ∑' k : ℕ, ‖h ((p : ℕ) ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖))
    (hpositive : ∀ p : ℕ, p.Prime → 0 < ∑' k : ℕ, h (p ^ k) / (p : ℝ) ^ k) :
    0 < ∑' n : ℕ, h n / (n : ℝ) := by
  apply LocalToGlobal.tsum_pos_of_summable_prime_totals (f := fun n => h n / (n : ℝ))
  · simp
  · simp [hmul.map_one]
  · intro m n hmn
    rw [hmul.map_mul_of_coprime hmn, Nat.cast_mul, div_mul_div_comm]
  · simpa only [Nat.cast_pow] using hlocal
  · simpa only [Nat.cast_pow] using hprimes
  · simpa only [Nat.cast_pow] using hpositive

/-- Quadratic bounds away from finitely many primes make the prime-local norm
totals summable. Local convergence at each individual prime is a separate
hypothesis of the global theorems below. -/
theorem summable_prime_norm_totals_of_quadratic_bound (h : ArithmeticFunction ℝ)
    (S : Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → p ∉ S →
      (∑' k : ℕ, ‖h (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖) ≤ C / (p : ℝ) ^ 2) :
    Summable (fun p : Nat.Primes =>
      ∑' k : ℕ, ‖h ((p : ℕ) ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖) :=
  LocalToGlobal.summable_primes_of_quadratic_bound
    (a := fun p => ∑' k : ℕ, ‖h (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖) S C hC
    (fun _ _ => tsum_nonneg (fun _ => norm_nonneg _)) hbound

/-- A finite-exception local-to-global criterion: absolute convergence of each
prime-power series, together with a uniform `C / p²` bound outside `S`, implies
absolute convergence of `∑ h(n)/n`. -/
theorem summable_norm_div_of_quadratic_local_bound {h : ArithmeticFunction ℝ}
    (hmul : h.IsMultiplicative)
    (hlocal : ∀ p : ℕ, p.Prime →
      Summable (fun k : ℕ => ‖h (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖))
    (S : Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → p ∉ S →
      (∑' k : ℕ, ‖h (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖) ≤ C / (p : ℝ) ^ 2) :
    Summable (fun n : ℕ => ‖h n / (n : ℝ)‖) :=
  summable_norm_div_of_summable_prime_totals hmul hlocal
    (summable_prime_norm_totals_of_quadratic_bound h S C hC hbound)

/-- The signed Euler product under the finite-exception quadratic local bound. -/
theorem eulerProduct_div_of_quadratic_local_bound {h : ArithmeticFunction ℝ}
    (hmul : h.IsMultiplicative)
    (hlocal : ∀ p : ℕ, p.Prime →
      Summable (fun k : ℕ => ‖h (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖))
    (S : Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → p ∉ S →
      (∑' k : ℕ, ‖h (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖) ≤ C / (p : ℝ) ^ 2) :
    HasProd (fun p : Nat.Primes => ∑' k : ℕ, h ((p : ℕ) ^ k) / (p : ℝ) ^ k)
      (∑' n : ℕ, h n / (n : ℝ)) :=
  eulerProduct_div_of_summable_prime_totals hmul hlocal
    (summable_prime_norm_totals_of_quadratic_bound h S C hC hbound)

/-- Positive signed local factors make the sum strictly positive, under local
absolute convergence and a quadratic local norm bound away from finitely many
primes. There is no sign restriction on the coefficients `h n`. -/
theorem tsum_div_pos_of_quadratic_local_bound {h : ArithmeticFunction ℝ}
    (hmul : h.IsMultiplicative)
    (hlocal : ∀ p : ℕ, p.Prime →
      Summable (fun k : ℕ => ‖h (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖))
    (S : Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → p ∉ S →
      (∑' k : ℕ, ‖h (p ^ (k + 1)) / (p : ℝ) ^ (k + 1)‖) ≤ C / (p : ℝ) ^ 2)
    (hpositive : ∀ p : ℕ, p.Prime → 0 < ∑' k : ℕ, h (p ^ k) / (p : ℝ) ^ k) :
    0 < ∑' n : ℕ, h n / (n : ℝ) :=
  tsum_div_pos_of_summable_prime_totals hmul hlocal
    (summable_prime_norm_totals_of_quadratic_bound h S C hC hbound) hpositive

end RootMean975
