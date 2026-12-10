import Submission.Root975Complete
import Mathlib.NumberTheory.Chebyshev

/-!
# Arithmetic upper-bound estimates for Erdős 975

This file proves the main pointwise divisor alternative and the relative
root-weighted friable sieve estimate used in Section 7 of Elsholtz--Tao,
`egyptian-count17.tex` (arXiv:1107.1010). Existing root means and prime-power
bounds are imported, not postulated or re-proved.

## Main results

* `divisor_count_short_or_smooth`: every `m ≤ X^D` is controlled either by
  short divisors or by large smooth divisors with an explicit exponential loss.
  The ordered prime-prefix factorization is constructed in the proof.
* `smoothTailMass_le_chebyshev_exp`: a relative Rankin estimate retaining the
  original finite harmonic mass. It uses a nonnegative convolution majorant,
  all prime-power Euler factors, and Chebyshev's bound, not a prime number theorem.
* `exists_friableRootSum_decay`: for every irreducible polynomial of positive
  degree, sufficiently large `r` gains `exp(-r log r / 16)` in the stated range.
* `exists_summed_friableRootSum_bound`: this saving absorbs every fixed
  exponential loss, uniformly over arbitrary finite families of bands.
* `exists_shortSmoothMajorant_upper`: the corresponding polynomial-value
  short-plus-smooth expression is `O_f(N log N)`.

## Precise limitation

The pointwise alternative allows small primes and very large `r`, whereas the
summed sieve estimate requires `r ≤ Y` and `log Y ≥ 1`. Removing or controlling
that exceptional range (and connecting the varying prime cutoffs to common
bands) remains necessary. The full `Balanced975Reduction.divisorSum` upper
bound and higher-degree convergence are **not** asserted here. The original
source conjecture is not imported.
-/

set_option autoImplicit false

noncomputable section

open Finset Polynomial Filter
open scoped Topology

namespace Erdos975Upper

/-- Multiplicative extension of prescribed positive-exponent local values.
The values `F p 0` are ignored. -/
def primePowerLift (F : ℕ → ℕ → ℝ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else n.factorization.prod F
  map_zero' := by simp

@[simp] theorem primePowerLift_one (F : ℕ → ℕ → ℝ) : primePowerLift F 1 = 1 := by
  simp [primePowerLift]

theorem primePowerLift_isMultiplicative (F : ℕ → ℕ → ℝ) :
    (primePowerLift F).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨primePowerLift_one F, ?_⟩
  intro m n hm hn hmn
  simp only [primePowerLift, ArithmeticFunction.coe_mk, if_neg hm, if_neg hn,
    if_neg (mul_ne_zero hm hn)]
  rw [Nat.factorization_mul_of_coprime hmn,
    Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors]

theorem primePowerLift_prime_pow (F : ℕ → ℕ → ℝ) {p k : ℕ}
    (hp : p.Prime) (hk : k ≠ 0) : primePowerLift F (p ^ k) = F p k := by
  change (if p ^ k = 0 then 0 else (p ^ k).factorization.prod F) = F p k
  rw [if_neg (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
  simp only [Finsupp.prod, Finsupp.support_single _ hk, prod_singleton, Finsupp.single_eq_same]

theorem primePowerLift_nonneg {F : ℕ → ℕ → ℝ}
    (hF : ∀ p k : ℕ, p.Prime → 0 < k → 0 ≤ F p k) (n : ℕ) :
    0 ≤ primePowerLift F n := by
  by_cases hn : n = 0
  · simp [hn]
  simp only [primePowerLift, ArithmeticFunction.coe_mk, if_neg hn, Finsupp.prod]
  apply prod_nonneg
  intro p hp
  exact hF p _ (Nat.prime_of_mem_primeFactors hp)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))

/-- Prime-power comparison suffices for nonnegative multiplicative functions. -/
theorem multiplicative_le_of_prime_powers {a b : ArithmeticFunction ℝ}
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative)
    (ha0 : ∀ n, 0 ≤ a n)
    (h : ∀ p k : ℕ, p.Prime → a (p ^ k) ≤ b (p ^ k)) (n : ℕ) :
    a n ≤ b n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [ha.multiplicative_factorization a hn, hb.multiplicative_factorization b hn]
  exact prod_le_prod (fun p _ => ha0 _) (fun p hp => h p _ (Nat.prime_of_mem_primeFactors hp))

/-- Restrict an arithmetic function to numbers supported on a finite prime set. -/
def smoothRestriction (a : ArithmeticFunction ℝ) (S : Finset ℕ) : ArithmeticFunction ℝ where
  toFun n := if n ∈ Nat.factoredNumbers S then a n else 0
  map_zero' := by simp [Nat.mem_factoredNumbers]

@[simp] theorem smoothRestriction_apply (a : ArithmeticFunction ℝ) (S : Finset ℕ) (n : ℕ) :
    smoothRestriction a S n = if n ∈ Nat.factoredNumbers S then a n else 0 := rfl

theorem smoothRestriction_nonneg {a : ArithmeticFunction ℝ} (ha : ∀ n, 0 ≤ a n)
    (S : Finset ℕ) (n : ℕ) : 0 ≤ smoothRestriction a S n := by
  dsimp [smoothRestriction]
  split_ifs
  · exact ha n
  · exact le_rfl

theorem smoothRestriction_isMultiplicative {a : ArithmeticFunction ℝ}
    (ha : a.IsMultiplicative) (S : Finset ℕ) : (smoothRestriction a S).IsMultiplicative := by
  refine ⟨by simp [Nat.mem_factoredNumbers, ha.map_one], ?_⟩
  intro m n hmn
  by_cases hm : m ∈ Nat.factoredNumbers S
  · by_cases hn : n ∈ Nat.factoredNumbers S
    · simp [hm, hn, Nat.mul_mem_factoredNumbers hm hn, ha.map_mul_of_coprime hmn]
    · have hmn' : m * n ∉ Nat.factoredNumbers S := fun h =>
        hn (Nat.mem_factoredNumbers_of_dvd h (dvd_mul_left n m))
      simp [hn, hmn']
  · have hmn' : m * n ∉ Nat.factoredNumbers S := fun h =>
      hm (Nat.mem_factoredNumbers_of_dvd h (dvd_mul_right m n))
    simp [hm, hmn']

/-- The nonnegative correction whose local value at `p^k`, `k>0`, is
`a(p^k) * ((p^k)^s - 1)`. It is not a Dirichlet inverse. -/
def rankinCorrection (a : ArithmeticFunction ℝ) (s : ℝ) : ArithmeticFunction ℝ :=
  primePowerLift (fun p k => a (p ^ k) * (((p ^ k : ℕ) : ℝ) ^ s - 1))

theorem rankinCorrection_nonneg {a : ArithmeticFunction ℝ} (ha0 : ∀ n, 0 ≤ a n)
    {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : 0 ≤ rankinCorrection a s n := by
  apply primePowerLift_nonneg _ n
  intro p k hp _
  apply mul_nonneg (ha0 _)
  exact sub_nonneg.mpr (Real.one_le_rpow (by exact_mod_cast Nat.one_le_pow k p hp.pos) hs)

/-- The elementary Rankin convolution inequality. Only the two end terms of
the convolution at a prime power are needed; positivity takes care of the rest. -/
theorem rankin_convolution_majorant {a : ArithmeticFunction ℝ}
    (ha : a.IsMultiplicative) (ha0 : ∀ n, 0 ≤ a n) {s : ℝ} (hs : 0 ≤ s)
    (n : ℕ) : a n * (n : ℝ) ^ s ≤ (a * rankinCorrection a s) n := by
  let t : ArithmeticFunction ℝ := ⟨fun n => a n * (n : ℝ) ^ s, by simp⟩
  have ht : t.IsMultiplicative := by
    refine ⟨by simp [t, ha.map_one], ?_⟩
    intro m n hmn
    simp only [t, ArithmeticFunction.coe_mk, ha.map_mul_of_coprime hmn,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  have ht0 : ∀ n, 0 ≤ t n := fun n => mul_nonneg (ha0 n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  apply multiplicative_le_of_prime_powers ht (ha.mul (primePowerLift_isMultiplicative _)) ht0 _ n
  intro p k hp
  by_cases hk : k = 0
  · simp [hk, t, ha.map_one]
  rw [Root975EulerCriterion.convolution_prime_pow a _ hp]
  have hend := sum_le_sum_of_subset_of_nonneg
    (s := ({0, k} : Finset ℕ)) (t := range (k + 1))
    (f := fun j => a (p ^ j) * rankinCorrection a s (p ^ (k - j)))
    (by intro j hj; simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl <;> simp)
    (fun j _ _ => mul_nonneg (ha0 _) (rankinCorrection_nonneg ha0 hs _))
  have hends : (∑ j ∈ ({0, k} : Finset ℕ), a (p ^ j) * rankinCorrection a s (p ^ (k - j))) =
      a (p ^ k) * ((p ^ k : ℕ) : ℝ) ^ s := by
    rw [sum_pair (Ne.symm hk)]
    simp only [pow_zero, ha.map_one, Nat.sub_zero, Nat.sub_self, rankinCorrection,
      primePowerLift_one, primePowerLift_prime_pow _ hp hk, one_mul, mul_one]
    ring
  rw [hends] at hend
  exact hend

/-- A convenient finite harmonic sum for a nonnegative arithmetic function. -/
def harmonicMass (a : ArithmeticFunction ℝ) (X : ℕ) : ℝ := ∑ n ∈ Icc 1 X, a n

theorem harmonicMass_nonneg {a : ArithmeticFunction ℝ} (ha : ∀ n, 0 ≤ a n) (X : ℕ) :
    0 ≤ harmonicMass a X := sum_nonneg (fun n _ => ha n)

theorem harmonicMass_mono {a : ArithmeticFunction ℝ} (ha : ∀ n, 0 ≤ a n) :
    Monotone (harmonicMass a) := by
  intro X Y hXY
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hXY) (fun n _ _ => ha n)

/-- The finite convolution bound that retains the original harmonic mass,
rather than losing a power of `log X` through a crude Euler-product estimate. -/
theorem harmonicMass_convolution_le {a b : ArithmeticFunction ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (X : ℕ) :
    harmonicMass (a * b) X ≤ harmonicMass a X * harmonicMass b X := by
  have h := Root975Mean.summatory_convolution a b X
  change harmonicMass (a * b) X = ∑ d ∈ Icc 1 X, b d * harmonicMass a (X / d) at h
  rw [h, mul_comm (harmonicMass a X), harmonicMass, sum_mul]
  apply sum_le_sum
  intro d _
  exact mul_le_mul_of_nonneg_left (harmonicMass_mono ha (Nat.div_le_self _ _)) (hb d)

/-- Finite smooth mass bounded by its finite Euler product. Global summability
is not required, only summability at each prime power. -/
theorem smooth_mass_le_eulerProduct {b : ArithmeticFunction ℝ}
    (hb : b.IsMultiplicative) (hb0 : ∀ n, 0 ≤ b n)
    (hloc : ∀ p : ℕ, p.Prime → Summable (fun k : ℕ => ‖b (p ^ k)‖))
    (S : Finset ℕ) (X : ℕ) :
    harmonicMass (smoothRestriction b S) X ≤
      ∏ p ∈ S with p.Prime, ∑' k : ℕ, b (p ^ k) := by
  obtain ⟨hs, hprod⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      hb.map_one hb.map_mul_of_coprime (fun {p} hp => hloc p hp) S
  rw [← hprod.tsum_eq]
  have hsum : harmonicMass (smoothRestriction b S) X =
      ∑ n ∈ (Icc 1 X).subtype (· ∈ Nat.factoredNumbers S), b n := by
    rw [sum_subtype_eq_sum_filter, sum_filter]
    rfl
  rw [hsum]
  exact hs.of_norm.sum_le_tsum _ (fun n _ => hb0 n)

/-- Smooth restriction respects Dirichlet convolution. -/
theorem smoothRestriction_convolution (a b : ArithmeticFunction ℝ) (S : Finset ℕ) :
    smoothRestriction (a * b) S = smoothRestriction a S * smoothRestriction b S := by
  ext n
  rw [smoothRestriction_apply, ArithmeticFunction.mul_apply]
  by_cases hn : n ∈ Nat.factoredNumbers S
  · rw [if_pos hn, ArithmeticFunction.mul_apply]
    apply sum_congr rfl
    intro d hd
    have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
    have h₁ : d.1 ∈ Nat.factoredNumbers S :=
      Nat.mem_factoredNumbers_of_dvd hn ⟨d.2, he.symm⟩
    have h₂ : d.2 ∈ Nat.factoredNumbers S :=
      Nat.mem_factoredNumbers_of_dvd hn ⟨d.1, by rw [mul_comm]; exact he.symm⟩
    simp [h₁, h₂]
  · rw [if_neg hn, ArithmeticFunction.mul_apply]
    symm
    apply sum_eq_zero
    intro d hd
    have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
    by_cases h₁ : d.1 ∈ Nat.factoredNumbers S
    · have h₂ : d.2 ∉ Nat.factoredNumbers S := fun h₂ =>
        hn (he ▸ Nat.mul_mem_factoredNumbers h₁ h₂)
      simp [h₂]
    · simp [h₁]

theorem convolution_nonneg {a b : ArithmeticFunction ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (n : ℕ) : 0 ≤ (a * b) n := by
  rw [ArithmeticFunction.mul_apply]
  exact sum_nonneg (fun d _ => mul_nonneg (ha _) (hb _))

/-- Root-weighted (or other nonnegative weighted) mass of large smooth numbers. -/
def smoothTailMass (a : ArithmeticFunction ℝ) (X : ℕ) (S : Finset ℕ) (Z : ℝ) : ℝ :=
  ∑ n ∈ (Icc 1 X).filter (fun n => n ∈ Nat.factoredNumbers S ∧ Z ≤ (n : ℝ)), a n

/-- A relative Rankin bound: the normalizing mass is the original finite
harmonic sum, not an unrelated logarithmic Euler-product majorant. -/
theorem smoothTailMass_rankin {a : ArithmeticFunction ℝ}
    (ha : a.IsMultiplicative) (ha0 : ∀ n, 0 ≤ a n) {s Z : ℝ}
    (hs : 0 ≤ s) (hZ : 0 < Z)
    (hloc : ∀ p : ℕ, p.Prime →
      Summable (fun k : ℕ => ‖rankinCorrection a s (p ^ k)‖))
    (X : ℕ) (S : Finset ℕ) :
    smoothTailMass a X S Z ≤ harmonicMass a X *
      (∏ p ∈ S with p.Prime, ∑' k : ℕ, rankinCorrection a s (p ^ k)) / Z ^ s := by
  let b := rankinCorrection a s
  have hb0 := rankinCorrection_nonneg ha0 hs
  have hc0 := convolution_nonneg
    (smoothRestriction_nonneg ha0 S) (smoothRestriction_nonneg hb0 S)
  have hmass : Z ^ s * smoothTailMass a X S Z ≤
      harmonicMass (smoothRestriction a S * smoothRestriction b S) X := by
    unfold smoothTailMass
    rw [mul_sum]
    calc
      (∑ n ∈ (Icc 1 X).filter (fun n => n ∈ Nat.factoredNumbers S ∧ Z ≤ (n : ℝ)),
          Z ^ s * a n) ≤
        ∑ n ∈ (Icc 1 X).filter (fun n => n ∈ Nat.factoredNumbers S ∧ Z ≤ (n : ℝ)),
          (smoothRestriction a S * smoothRestriction b S) n := by
        apply sum_le_sum
        intro n hn
        obtain ⟨_, hnS, hnZ⟩ := mem_filter.mp hn
        rw [← smoothRestriction_convolution, smoothRestriction_apply, if_pos hnS]
        calc
          Z ^ s * a n ≤ (n : ℝ) ^ s * a n :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hZ.le hnZ hs) (ha0 n)
          _ ≤ (a * b) n := by
            rw [mul_comm]
            exact rankin_convolution_majorant ha ha0 hs n
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hc0 n)
  have hrestr : harmonicMass (smoothRestriction a S) X ≤ harmonicMass a X := by
    apply sum_le_sum
    intro n _
    simp only [smoothRestriction_apply]
    split_ifs
    · exact le_rfl
    · exact ha0 n
  have hbound : harmonicMass (smoothRestriction a S * smoothRestriction b S) X ≤
      harmonicMass a X * (∏ p ∈ S with p.Prime, ∑' k : ℕ, b (p ^ k)) := by
    calc
      _ ≤ harmonicMass (smoothRestriction a S) X * harmonicMass (smoothRestriction b S) X :=
        harmonicMass_convolution_le (smoothRestriction_nonneg ha0 S)
          (smoothRestriction_nonneg hb0 S) X
      _ ≤ _ := mul_le_mul hrestr
        (smooth_mass_le_eulerProduct (primePowerLift_isMultiplicative _) hb0 hloc S X)
        (harmonicMass_nonneg (smoothRestriction_nonneg hb0 S) X)
        (harmonicMass_nonneg ha0 X)
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hZ s)).mpr (by
    rw [mul_comm]
    exact hmass.trans hbound)

/-- For `s ≤ 1/2`, the shifted geometric ratio is uniformly at most `3/4`.
Keeping this away from one is what makes all prime-power exponents harmless. -/
theorem prime_rpow_ratio_le {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : s ≤ 1 / 2) :
    (p : ℝ) ^ s / p ≤ 3 / 4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by positivity
  have hr : (p : ℝ) ^ s ≤ Real.sqrt p := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hs
  have hsq := Real.sq_sqrt hp0.le
  have hsqrt := Real.sqrt_nonneg (p : ℝ)
  apply (div_le_iff₀ hp0).mpr
  nlinarith [sq_nonneg ((p : ℝ) - 2)]

/-- Commutation of real powers with nonnegative integral powers. -/
theorem nat_pow_rpow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (s : ℝ) :
    (x ^ k) ^ s = (x ^ s) ^ k := by
  rw [← Real.rpow_natCast_mul hx, mul_comm (k : ℝ) s, Real.rpow_mul_natCast hx]

/-- Local absolute convergence for the Rankin correction. -/
theorem rankinCorrection_local_summable {a : ArithmeticFunction ℝ}
    (ha0 : ∀ n, 0 ≤ a n) {C s : ℝ} (hC : 0 ≤ C) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    {p : ℕ} (hp : p.Prime)
    (hbound : ∀ k : ℕ, 0 < k → a (p ^ k) ≤ C / (p : ℝ) ^ k) :
    Summable (fun k : ℕ => ‖rankinCorrection a s (p ^ k)‖) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  let q : ℝ := (p : ℝ) ^ s / p
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := lt_of_le_of_lt (prime_rpow_ratio_le hp hs) (by norm_num)
  have hg := (summable_geometric_of_lt_one hq0 hq1).mul_left C
  apply (summable_nat_add_iff 1).mp
  apply ((summable_nat_add_iff 1).mpr hg).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (rankinCorrection_nonneg ha0 hs0 _)]
  rw [rankinCorrection, primePowerLift_prime_pow _ hp (by omega : k + 1 ≠ 0)]
  have hr0 : 0 ≤ (((p ^ (k + 1) : ℕ) : ℝ) ^ s - 1) := by
    apply sub_nonneg.mpr
    exact Real.one_le_rpow (by exact_mod_cast Nat.one_le_pow (k + 1) p hp.pos) hs0
  calc
    _ ≤ (C / (p : ℝ) ^ (k + 1)) * (((p ^ (k + 1) : ℕ) : ℝ) ^ s - 1) :=
      mul_le_mul_of_nonneg_right (hbound _ (by omega)) hr0
    _ ≤ (C / (p : ℝ) ^ (k + 1)) * ((p ^ (k + 1) : ℕ) : ℝ) ^ s :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = C * q ^ (k + 1) := by
      simp only [q, Nat.cast_pow, nat_pow_rpow hp0.le, div_pow]
      ring

/-- Quantitative local Euler factor. The constant is absolute and includes
all prime powers, not just squarefree moduli. -/
theorem rankinCorrection_local_le {a : ArithmeticFunction ℝ}
    (ha0 : ∀ n, 0 ≤ a n) {C s : ℝ} (hC : 0 ≤ C) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    {p : ℕ} (hp : p.Prime)
    (hbound : ∀ k : ℕ, 0 < k → a (p ^ k) ≤ C / (p : ℝ) ^ k) :
    (∑' k : ℕ, rankinCorrection a s (p ^ k)) ≤
      1 + 8 * C * ((p : ℝ) ^ s - 1) / p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by positivity
  let u : ℝ := 1 / p
  let v : ℝ := (p : ℝ) ^ s / p
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu : u ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hv : v ≤ 3 / 4 := prime_rpow_ratio_le hp hs
  have huv : u ≤ v := by
    apply div_le_div_of_nonneg_right _ hp0.le
    exact Real.one_le_rpow (by linarith) hs0
  have hgu := hasSum_geometric_of_lt_one hu0 (by linarith : u < 1)
  have hgv := hasSum_geometric_of_lt_one hv0 (by linarith : v < 1)
  have hg := (hgv.sub hgu).mul_left C
  have hloc := (rankinCorrection_local_summable ha0 hC hs0 hs hp hbound).of_norm
  have hlocal : (∑' k : ℕ, rankinCorrection a s (p ^ k)) =
      1 + ∑' k : ℕ, rankinCorrection a s (p ^ (k + 1)) := by
    rw [hloc.tsum_eq_zero_add]
    simp only [pow_zero, rankinCorrection, primePowerLift_one]
  have hterm (k : ℕ) : rankinCorrection a s (p ^ (k + 1)) ≤
      C * (v ^ (k + 1) - u ^ (k + 1)) := by
    rw [rankinCorrection, primePowerLift_prime_pow _ hp (by omega : k + 1 ≠ 0)]
    have hr0 : 0 ≤ (((p ^ (k + 1) : ℕ) : ℝ) ^ s - 1) := by
      apply sub_nonneg.mpr
      exact Real.one_le_rpow (by exact_mod_cast Nat.one_le_pow (k + 1) p hp.pos) hs0
    calc
      _ ≤ C / (p : ℝ) ^ (k + 1) * (((p ^ (k + 1) : ℕ) : ℝ) ^ s - 1) :=
        mul_le_mul_of_nonneg_right (hbound _ (by omega)) hr0
      _ = _ := by
        simp only [u, v, Nat.cast_pow, nat_pow_rpow hp0.le, div_pow, one_pow]
        ring
  have htail : (∑' k : ℕ, rankinCorrection a s (p ^ (k + 1))) ≤
      C * ((1 - v)⁻¹ - (1 - u)⁻¹) := by
    calc
      _ ≤ ∑' k : ℕ, C * (v ^ (k + 1) - u ^ (k + 1)) :=
        ((summable_nat_add_iff 1).mpr hloc).tsum_le_tsum hterm
          ((summable_nat_add_iff 1).mpr hg.summable)
      _ = ∑' k : ℕ, C * (v ^ k - u ^ k) := by
        rw [hg.summable.tsum_eq_zero_add]
        simp
      _ = _ := hg.tsum_eq
  have hv1 : 0 < 1 - v := by linarith
  have hu1 : 0 < 1 - u := by linarith
  have hden : 1 / 8 ≤ (1 - v) * (1 - u) := by
    nlinarith [mul_nonneg (show 0 ≤ 3 / 4 - v by linarith) (show 0 ≤ 1 / 2 - u by linarith)]
  have hdiff : (1 - v)⁻¹ - (1 - u)⁻¹ = (v - u) / ((1 - v) * (1 - u)) := by
    field_simp
    ring
  have hsmall : (v - u) / ((1 - v) * (1 - u)) ≤ 8 * (v - u) := by
    apply (div_le_iff₀ (mul_pos hv1 hu1)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hden (sub_nonneg.mpr huv)]
  rw [hlocal]
  apply add_le_add_right
  calc
    _ ≤ C * ((1 - v)⁻¹ - (1 - u)⁻¹) := htail
    _ ≤ C * (8 * (v - u)) := by rw [hdiff]; exact mul_le_mul_of_nonneg_left hsmall hC
    _ = 8 * C * ((p : ℝ) ^ s - 1) / p := by dsimp [u, v]; ring

/-- Rankin's bound with an explicit local-prime exponential and the *same*
finite harmonic mass. No estimate on the average of `a` is needed here. -/
theorem smoothTailMass_le_prime_exp {a : ArithmeticFunction ℝ}
    (ha : a.IsMultiplicative) (ha0 : ∀ n, 0 ≤ a n) {C s Z : ℝ}
    (hC : 0 ≤ C) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) (hZ : 0 < Z)
    (hbound : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k → a (p ^ k) ≤ C / (p : ℝ) ^ k)
    (X : ℕ) (S : Finset ℕ) :
    smoothTailMass a X S Z ≤ harmonicMass a X *
      Real.exp (8 * C * (∑ p ∈ S with p.Prime, ((p : ℝ) ^ s - 1) / p) - s * Real.log Z) := by
  have hloc := fun p hp => rankinCorrection_local_summable ha0 hC hs0 hs hp (hbound p hp)
  have hprod : (∏ p ∈ S with p.Prime, ∑' k : ℕ, rankinCorrection a s (p ^ k)) ≤
      Real.exp (8 * C * ∑ p ∈ S with p.Prime, ((p : ℝ) ^ s - 1) / p) := by
    rw [mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p _
      exact tsum_nonneg (fun k => rankinCorrection_nonneg ha0 hs0 _)
    · intro p hp
      have hprime := (mem_filter.mp hp).2
      calc
        _ ≤ 1 + 8 * C * ((p : ℝ) ^ s - 1) / p :=
          rankinCorrection_local_le ha0 hC hs0 hs hprime (hbound p hprime)
        _ ≤ Real.exp (8 * C * (((p : ℝ) ^ s - 1) / p)) := by
          simpa only [mul_div_assoc, add_comm] using
            Real.add_one_le_exp (8 * C * (((p : ℝ) ^ s - 1) / p))
  calc
    _ ≤ harmonicMass a X *
        (∏ p ∈ S with p.Prime, ∑' k : ℕ, rankinCorrection a s (p ^ k)) / Z ^ s :=
      smoothTailMass_rankin ha ha0 hs0 hZ hloc X S
    _ ≤ harmonicMass a X * Real.exp (8 * C *
        (∑ p ∈ S with p.Prime, ((p : ℝ) ^ s - 1) / p)) / Z ^ s :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (harmonicMass_nonneg ha0 X))
        (Real.rpow_nonneg hZ.le s)
    _ = _ := by
      rw [Real.rpow_def_of_pos hZ, mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring

/-- Discrete partial summation with the endpoint at zero explicitly totalized. -/
theorem harmonic_partial_summation (w : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, w n / n) = (∑ n ∈ Icc 1 N, w n) / N +
      ∑ k ∈ range N, ((∑ n ∈ Icc 1 k, w n) / k) / ((k : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih,
      sum_Icc_succ_top (by omega : 1 ≤ N + 1), sum_range_succ]
    by_cases hN : N = 0
    · simp [hN]
    · have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hn1 : (N : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring

/-- Chebyshev's theorem supplies the needed prime logarithmic sum without
using a prime number theorem or a Mertens asymptotic. -/
theorem prime_log_div_sum_le (Y : ℕ) :
    (∑ p ∈ Y.primesLE, Real.log (p : ℝ) / p) ≤
      Real.log 4 * (2 + Real.log (Y : ℝ)) := by
  let w : ℕ → ℝ := fun n => if n.Prime then Real.log (n : ℝ) else 0
  have htheta (N : ℕ) : (∑ n ∈ Icc 1 N, w n) = Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_Icc_one, sum_filter]
  have hw (N : ℕ) : (∑ n ∈ Icc 1 N, w n) / N ≤ Real.log 4 := by
    by_cases hN : N = 0
    · simp [hN]
      positivity
    · rw [htheta]
      exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hN : (0 : ℝ) < N)).mpr
        (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N))
  have h4 : 0 ≤ Real.log 4 := by positivity
  have hsum : (∑ p ∈ Y.primesLE, Real.log (p : ℝ) / p) =
      ∑ n ∈ Icc 1 Y, w n / n := by
    rw [Nat.primesLE_eq_filter_Icc_one, sum_filter]
    apply sum_congr rfl
    intro n _
    dsimp [w]
    split_ifs <;> simp
  rw [hsum, harmonic_partial_summation]
  calc
    _ ≤ Real.log 4 + ∑ k ∈ range Y, Real.log 4 / ((k : ℝ) + 1) := by
      apply add_le_add (hw Y)
      exact sum_le_sum (fun k _ => div_le_div_of_nonneg_right (hw k) (by positivity))
    _ = Real.log 4 * (1 + (harmonic Y : ℝ)) := by
      rw [Root975Transfer.harmonic_eq_real_sum]
      simp only [div_eq_mul_inv, one_mul, ← mul_sum]
      ring
    _ ≤ Real.log 4 * (2 + Real.log (Y : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ h4
      linarith [harmonic_le_one_add_log Y]

/-- The elementary tangent-line inequality behind the Rankin tilt. -/
theorem rpow_sub_one_le {x : ℝ} (hx : 0 < x) (s : ℝ) :
    x ^ s - 1 ≤ s * Real.log x * x ^ s := by
  rw [Real.rpow_def_of_pos hx]
  have ht := Real.add_one_le_exp (-(Real.log x * s))
  have hmul := mul_le_mul_of_nonneg_left ht (Real.exp_pos (Real.log x * s)).le
  have heq : Real.exp (Real.log x * s) * Real.exp (-(Real.log x * s)) = 1 := by
    rw [← Real.exp_add]
    simp
  nlinarith

/-- An explicit Chebyshev estimate for the tilted local prime sum. -/
theorem prime_rpow_sub_one_sum_le (Y : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∑ p ∈ Y.primesLE, ((p : ℝ) ^ s - 1) / p) ≤
      s * (Y : ℝ) ^ s * (Real.log 4 * (2 + Real.log (Y : ℝ))) := by
  calc
    _ ≤ ∑ p ∈ Y.primesLE, s * (Y : ℝ) ^ s * (Real.log (p : ℝ) / p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpY, hprime⟩ := Nat.mem_primesLE.mp hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hpYr : (p : ℝ) ≤ Y := by exact_mod_cast hpY
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      calc
        _ ≤ (s * Real.log (p : ℝ) * (p : ℝ) ^ s) / p :=
          div_le_div_of_nonneg_right (rpow_sub_one_le hp0 s) hp0.le
        _ ≤ (s * Real.log (p : ℝ) * (Y : ℝ) ^ s) / p :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp0.le hpYr hs) (mul_nonneg hs hlog)) hp0.le
        _ = _ := by ring
    _ = s * (Y : ℝ) ^ s * (∑ p ∈ Y.primesLE, Real.log (p : ℝ) / p) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (prime_log_div_sum_le Y) (by positivity)

/-- **Root-weighted friable estimate, general multiplicative form.**
All prime powers are included. The assumptions are just positivity,
multiplicativity, and a uniform local bound `a(p^k) ≤ C/p^k`. -/
theorem smoothTailMass_le_chebyshev_exp {a : ArithmeticFunction ℝ}
    (ha : a.IsMultiplicative) (ha0 : ∀ n, 0 ≤ a n) {C s Z : ℝ}
    (hC : 0 ≤ C) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) (hZ : 0 < Z)
    (hbound : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k → a (p ^ k) ≤ C / (p : ℝ) ^ k)
    (X Y : ℕ) :
    smoothTailMass a X Y.primesLE Z ≤ harmonicMass a X *
      Real.exp (8 * C * s * (Y : ℝ) ^ s * (Real.log 4 * (2 + Real.log (Y : ℝ))) -
        s * Real.log Z) := by
  have h := smoothTailMass_le_prime_exp ha ha0 hC hs0 hs hZ hbound X Y.primesLE
  have hfilter : (Y.primesLE.filter Nat.Prime) = Y.primesLE :=
    filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  rw [hfilter] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (harmonicMass_nonneg ha0 X))
  have ht := mul_le_mul_of_nonneg_left (prime_rpow_sub_one_sum_le Y hs0)
    (show 0 ≤ 8 * C by positivity)
  nlinarith

/-- **Superexponential friable saving.** Take `s = log r / (2 log Y)`.
The range `r ≤ Y` keeps `s ≤ 1/2`; this is essential and is not silently
assumed for arbitrarily small smoothness thresholds. -/
theorem smoothTailMass_le_exp_neg_r_log_r {a : ArithmeticFunction ℝ}
    (ha : a.IsMultiplicative) (ha0 : ∀ n, 0 ≤ a n) {C r Z : ℝ}
    (hC : 0 ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k → a (p ^ k) ≤ C / (p : ℝ) ^ k)
    (X Y : ℕ) (hr : 1 ≤ r) (hrY : r ≤ Y) (hY : 1 ≤ Real.log (Y : ℝ))
    (hZ : 0 < Z) (hZY : (r / 4) * Real.log (Y : ℝ) ≤ Real.log Z)
    (hrbig : 192 * C * Real.log 4 ≤ Real.sqrt r) :
    smoothTailMass a X Y.primesLE Z ≤
      harmonicMass a X * Real.exp (-(r * Real.log r) / 16) := by
  have hr0 : 0 < r := by linarith
  have hYr : 0 < (Y : ℝ) := lt_of_lt_of_le hr0 hrY
  have hlogY : 0 < Real.log (Y : ℝ) := by linarith
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr
  let s : ℝ := Real.log r / (2 * Real.log (Y : ℝ))
  have hs0 : 0 ≤ s := div_nonneg hlogr (by positivity)
  have hs : s ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.log (Y : ℝ))).mpr
    have hl := Real.log_le_log hr0 hrY
    linarith
  have hslog : s * Real.log (Y : ℝ) = Real.log r / 2 := by
    dsimp [s]
    field_simp
  have htilt : (Y : ℝ) ^ s = Real.sqrt r := by
    rw [Real.rpow_def_of_pos hYr, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr0]
    congr 1
    nlinarith [hslog]
  have hmain := smoothTailMass_le_chebyshev_exp ha ha0 hC hs0 hs hZ hbound X Y
  rw [htilt] at hmain
  have h4 : 0 ≤ Real.log 4 := by positivity
  have hroot : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hrootsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
  have hbudget : 12 * C * Real.log 4 * Real.sqrt r ≤ r / 16 := by
    have h := mul_le_mul_of_nonneg_right hrbig hroot
    nlinarith
  have hpos := mul_le_mul_of_nonneg_left (show 2 + Real.log (Y : ℝ) ≤ 3 * Real.log (Y : ℝ) by linarith)
    (show 0 ≤ 8 * C * s * Real.sqrt r * Real.log 4 by positivity)
  have hneg := mul_le_mul_of_nonneg_left hZY hs0
  have hgain := mul_le_mul_of_nonneg_right hbudget hlogr
  have heq₁ : 8 * C * s * Real.sqrt r * Real.log 4 * (3 * Real.log (Y : ℝ)) =
      12 * C * Real.log 4 * Real.sqrt r * Real.log r := by
    calc
      _ = (24 * C * Real.log 4 * Real.sqrt r) * (s * Real.log (Y : ℝ)) := by ring
      _ = _ := by rw [hslog]; ring
  have heq₂ : s * ((r / 4) * Real.log (Y : ℝ)) = r * Real.log r / 8 := by
    calc
      _ = r / 4 * (s * Real.log (Y : ℝ)) := by ring
      _ = _ := by rw [hslog]; ring
  rw [heq₁] at hpos
  rw [heq₂] at hneg
  refine hmain.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (harmonicMass_nonneg ha0 X))
  nlinarith

/-- The exponential losses in the divisor decomposition are summable against
the friable saving, for *every* fixed base. -/
theorem summable_pow_mul_exp_neg_mul_log (A : ℝ) (hA : 0 ≤ A) {c : ℝ} (hc : 0 < c) :
    Summable (fun r : ℕ => A ^ r * Real.exp (-c * (r : ℝ) * Real.log (r : ℝ))) := by
  let B : ℝ := max 1 A
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAB : A ≤ B := le_max_right _ _
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlarge : ∀ᶠ r : ℕ in atTop, (Real.log B + 1) / c ≤ Real.log (r : ℝ) :=
    hlog.eventually_ge_atTop _
  have hg : Summable (fun r : ℕ => (Real.exp (-1)) ^ r) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; norm_num)
  apply hg.of_norm_bounded_eventually_nat
  filter_upwards [hlarge] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ A ^ r * Real.exp (-c * (r : ℝ) * Real.log (r : ℝ)))]
  calc
    _ ≤ B ^ r * Real.exp (-c * (r : ℝ) * Real.log (r : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA hAB r) (Real.exp_pos _).le
    _ = Real.exp ((r : ℝ) * Real.log B - c * (r : ℝ) * Real.log (r : ℝ)) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hB,
        show -c * (r : ℝ) * Real.log (r : ℝ) = -(c * (r : ℝ) * Real.log (r : ℝ)) by ring,
        Real.exp_neg, div_eq_mul_inv]
    _ ≤ Real.exp (-(r : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hr' := (div_le_iff₀ hc).mp hr
      nlinarith [mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg r)]
    _ = (Real.exp (-1)) ^ r := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- The precise root weight used throughout this file. -/
def rootWeight (f : ℤ[X]) : ArithmeticFunction ℝ :=
  Root975EulerCriterion.weighted (Root975Mean.rootCoeff f)

@[simp] theorem rootWeight_apply (f : ℤ[X]) (n : ℕ) :
    rootWeight f n = (Root975Mean.rootCount f n : ℝ) / n := rfl

theorem rootWeight_nonneg (f : ℤ[X]) (n : ℕ) : 0 ≤ rootWeight f n := by
  rw [rootWeight_apply]
  positivity

theorem rootWeight_isMultiplicative (f : ℤ[X]) : (rootWeight f).IsMultiplicative :=
  Root975EulerCriterion.weighted_isMultiplicative (Root975Mean.rootCoeff_isMultiplicative f)

@[simp] theorem harmonicMass_rootWeight (f : ℤ[X]) (X : ℕ) :
    harmonicMass (rootWeight f) X = Root975Transfer.rootHarmonic f X := rfl

/-- Weighted moduli `Z ≤ d ≤ X` all of whose prime factors are at most `Y`. -/
def friableRootSum (f : ℤ[X]) (X Y : ℕ) (Z : ℝ) : ℝ :=
  smoothTailMass (rootWeight f) X Y.primesLE Z

/-- **Unconditional relative Rankin bound for every irreducible polynomial of
positive degree.** There are no sign or monicity restrictions. -/
theorem exists_friableRootSum_bound (f : ℤ[X]) (hf : Irreducible f) (hd : 1 ≤ f.natDegree) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y : ℕ) (s Z : ℝ), 0 ≤ s → s ≤ 1 / 2 → 0 < Z →
      friableRootSum f X Y Z ≤ Root975Transfer.rootHarmonic f X *
        Real.exp (8 * C * s * (Y : ℝ) ^ s * (Real.log 4 * (2 + Real.log (Y : ℝ))) -
          s * Real.log Z) := by
  obtain ⟨C, hC⟩ := Root975Mean.exists_uniform_prime_pow_rootCount_bound f hf hd
  refine ⟨C, Nat.cast_nonneg C, fun X Y s Z hs0 hs hZ => ?_⟩
  apply smoothTailMass_le_chebyshev_exp (rootWeight_isMultiplicative f) (rootWeight_nonneg f)
    (Nat.cast_nonneg C) hs0 hs hZ _ X Y
  intro p hp k _
  simp only [rootWeight_apply, Nat.cast_pow]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hC p hp k)) (by positivity)

/-- **Unconditional superexponential root-weighted friable saving.**
The threshold `R` depends only on `f`. The displayed range assumptions are
exactly the ones needed by the Rankin parameter; the small-prime exceptional
range in the Erdős--Tao decomposition is not being concealed. -/
theorem exists_friableRootSum_decay (f : ℤ[X]) (hf : Irreducible f) (hd : 1 ≤ f.natDegree) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ (X Y r : ℕ) (Z : ℝ), R ≤ r → r ≤ Y →
      1 ≤ Real.log (Y : ℝ) → 0 < Z →
      ((r : ℝ) / 4) * Real.log (Y : ℝ) ≤ Real.log Z →
      friableRootSum f X Y Z ≤ Root975Transfer.rootHarmonic f X *
        Real.exp (-((r : ℝ) * Real.log (r : ℝ)) / 16) := by
  obtain ⟨C, hC⟩ := Root975Mean.exists_uniform_prime_pow_rootCount_bound f hf hd
  have hlarge : ∀ᶠ r : ℕ in atTop, 192 * (C : ℝ) * Real.log 4 ≤ Real.sqrt (r : ℝ) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  obtain ⟨R, hR⟩ := eventually_atTop.mp hlarge
  refine ⟨max 1 R, le_max_left _ _, fun X Y r Z hr hrY hY hZ hZY => ?_⟩
  apply smoothTailMass_le_exp_neg_r_log_r (rootWeight_isMultiplicative f) (rootWeight_nonneg f)
    (Nat.cast_nonneg C) _ X Y _ (by exact_mod_cast hrY) hY hZ hZY
    (hR r ((le_max_right _ _).trans hr))
  · intro p hp k _
    simp only [rootWeight_apply, Nat.cast_pow]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hC p hp k)) (by positivity)
  · exact_mod_cast (le_max_left 1 R).trans hr

/-- Dropping all smoothness and size restrictions only increases the mass. -/
theorem friableRootSum_le_rootHarmonic (f : ℤ[X]) (X Y : ℕ) (Z : ℝ) :
    friableRootSum f X Y Z ≤ Root975Transfer.rootHarmonic f X := by
  unfold friableRootSum smoothTailMass Root975Transfer.rootHarmonic
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => rootWeight_nonneg f n)

/-- **The summed friable sieve estimate.** Arbitrary fixed exponential losses
are absorbed, uniformly in the number of smoothness bands and in their
cutoffs. This is the analytic estimate used after the Erdős--Tao divisor
classification; no such classification is assumed or claimed by this theorem. -/
theorem exists_summed_friableRootSum_bound (f : ℤ[X]) (hf : Irreducible f)
    (hd : 1 ≤ f.natDegree) (A : ℝ) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : ℕ) (I : Finset ℕ) (Y : ℕ → ℕ) (Z : ℕ → ℝ),
      (∀ r ∈ I, r ≤ Y r ∧ 1 ≤ Real.log (Y r : ℝ) ∧ 0 < Z r ∧
        ((r : ℝ) / 4) * Real.log (Y r : ℝ) ≤ Real.log (Z r)) →
      (∑ r ∈ I, A ^ r * friableRootSum f X (Y r) (Z r)) ≤
        K * Root975Transfer.rootHarmonic f X := by
  obtain ⟨R, _, hR⟩ := exists_friableRootSum_decay f hf hd
  let w : ℕ → ℝ := fun r =>
    if r < R then A ^ r else A ^ r * Real.exp (-((r : ℝ) * Real.log (r : ℝ)) / 16)
  have hw0 : ∀ r, 0 ≤ w r := by
    intro r
    dsimp [w]
    split_ifs <;> positivity
  have hws : Summable w := by
    have hs := summable_pow_mul_exp_neg_mul_log A hA (by norm_num : (0 : ℝ) < 1 / 16)
    have heq : w =ᶠ[cofinite] (fun r : ℕ => A ^ r * Real.exp (-(1 / 16 : ℝ) * r * Real.log (r : ℝ))) := by
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop R] with r hr
      dsimp [w]
      rw [if_neg (not_lt_of_ge hr)]
      congr 2
      ring
    exact (summable_congr_cofinite heq).mpr hs
  refine ⟨(∑' r : ℕ, w r) + 1, by have ht : 0 ≤ ∑' r : ℕ, w r := tsum_nonneg hw0; linarith, ?_⟩
  intro X I Y Z hcond
  have hH : 0 ≤ Root975Transfer.rootHarmonic f X := Root975Transfer.rootHarmonic_nonneg f X
  calc
    _ ≤ ∑ r ∈ I, w r * Root975Transfer.rootHarmonic f X := by
      apply sum_le_sum
      intro r hr
      dsimp [w]
      split_ifs with hsmall
      · exact mul_le_mul_of_nonneg_left (friableRootSum_le_rootHarmonic f X (Y r) (Z r))
          (pow_nonneg hA r)
      · obtain ⟨hrY, hY, hZ, hZY⟩ := hcond r hr
        have ht := mul_le_mul_of_nonneg_left
          (hR X (Y r) r (Z r) (by omega) hrY hY hZ hZY) (pow_nonneg hA r)
        convert ht using 1
        ring
    _ = (∑ r ∈ I, w r) * Root975Transfer.rootHarmonic f X := by rw [sum_mul]
    _ ≤ (∑' r : ℕ, w r) * Root975Transfer.rootHarmonic f X :=
      mul_le_mul_of_nonneg_right (hws.sum_le_tsum I (fun r _ => hw0 r)) hH
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hH

/- ## Elementary divisor decomposition -/

/-- The relevant large smooth divisors, defined using literal `Nat.divisors`.
In particular this set is empty at `m = 0`. -/
def smoothLargeDivisors (m X Y : ℕ) (Z : ℝ) : Finset ℕ :=
  m.divisors.filter (fun d => d ≤ X ∧ d ∈ Nat.factoredNumbers Y.primesLE ∧ Z ≤ (d : ℝ))

/-- Divisor-count submultiplicativity, including zero arguments. -/
theorem divisor_count_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

/-- The crude pointwise divisor bound in terms of prime factors counted with
multiplicity. No squarefreeness hypothesis is used. -/
theorem divisor_count_le_two_pow_length (b : ℕ) :
    b.divisors.card ≤ 2 ^ b.primeFactorsList.length := by
  by_cases hb : b = 0
  · simp [hb]
  have hlist : ∀ L : List ℕ, (∀ p ∈ L, p.Prime) → L.prod.divisors.card ≤ 2 ^ L.length := by
    intro L
    induction L with
    | nil => simp
    | cons p L ih =>
      intro hL
      have hp := hL p (by simp)
      have ht := ih (fun q hq => hL q (by simp [hq]))
      have hcard : p.divisors.card = 2 := by
        rw [← ArithmeticFunction.sigma_zero_apply,
          ← pow_one p, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
      simp only [List.prod_cons, List.length_cons, pow_succ]
      calc
        _ ≤ p.divisors.card * L.prod.divisors.card := divisor_count_mul_le _ _
        _ ≤ 2 * 2 ^ L.length := by rw [hcard]; exact Nat.mul_le_mul_left _ ht
        _ = _ := by omega
  simpa only [Nat.prod_primeFactorsList hb] using
    hlist b.primeFactorsList (fun p hp => Nat.prime_of_mem_primeFactorsList hp)

/-- Pairing a divisor with its complementary divisor puts at least half of
all divisors above every real threshold whose square is at most `a`. -/
theorem divisor_count_le_twice_large (a : ℕ) (Z : ℝ) (hZ : Z ^ 2 ≤ (a : ℝ)) :
    a.divisors.card ≤ 2 * (a.divisors.filter (fun d : ℕ => Z ≤ (d : ℝ))).card := by
  have hpoint : ∀ d ∈ a.divisors, (1 : ℕ) ≤
      (if Z ≤ (d : ℝ) then 1 else 0) + (if Z ≤ (a / d : ℕ) then 1 else 0) := by
    intro d hd
    have hprod : (d : ℝ) * (a / d : ℕ) = a := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hcover : Z ≤ (d : ℝ) ∨ Z ≤ (a / d : ℕ) := by
      by_contra h
      push Not at h
      have hZ0 : 0 < Z := lt_of_le_of_lt (Nat.cast_nonneg d) h.1
      have ht : (d : ℝ) * (a / d : ℕ) < Z * Z :=
        (mul_le_mul_of_nonneg_right h.1.le (Nat.cast_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left h.2 hZ0)
      nlinarith
    rcases hcover with h | h <;> simp [h]
  have hsum := sum_le_sum hpoint
  rw [sum_add_distrib, Nat.sum_div_divisors a (fun d => if Z ≤ (d : ℝ) then (1 : ℕ) else 0)] at hsum
  simpa only [sum_const, smul_eq_mul, mul_one, sum_boole, two_mul, Nat.cast_id] using hsum

/-- **Combinatorial short-factor estimate.** A smooth factor `a` in `[Z²,X]`
controls `τ(a*b)` by large smooth divisors, with an exponential loss only in
the number of prime factors of the remaining cofactor `b`. This is the core
pointwise step in the Erdős--Tao prefix decomposition. -/
theorem divisor_count_le_smooth_of_factorization {a b X Y : ℕ} {Z : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (haX : a ≤ X)
    (hasmooth : a ∈ Nat.factoredNumbers Y.primesLE) (hZa : Z ^ 2 ≤ (a : ℝ)) :
    (a * b).divisors.card ≤ 2 ^ (b.primeFactorsList.length + 1) *
      (smoothLargeDivisors (a * b) X Y Z).card := by
  have hsub : a.divisors.filter (fun d : ℕ => Z ≤ (d : ℝ)) ⊆
      smoothLargeDivisors (a * b) X Y Z := by
    intro d hd
    obtain ⟨hd, hZd⟩ := mem_filter.mp hd
    have hda := Nat.dvd_of_mem_divisors hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hda.trans (dvd_mul_right _ _), mul_ne_zero ha hb⟩,
      (Nat.divisor_le hd).trans haX, Nat.mem_factoredNumbers_of_dvd hasmooth hda, hZd⟩
  calc
    _ ≤ a.divisors.card * b.divisors.card := divisor_count_mul_le _ _
    _ ≤ (2 * (a.divisors.filter (fun d : ℕ => Z ≤ (d : ℝ))).card) * 2 ^ b.primeFactorsList.length :=
      Nat.mul_le_mul (divisor_count_le_twice_large a Z hZa) (divisor_count_le_two_pow_length b)
    _ ≤ (2 * (smoothLargeDivisors (a * b) X Y Z).card) * 2 ^ b.primeFactorsList.length :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_card hsub))
    _ = _ := by rw [pow_succ]; ring

/-- A rough number of polynomially bounded size has few prime factors.
This formulation uses integral powers only. -/
theorem primeFactorsList_length_le_of_rough {b L K : ℕ} (hb : b ≠ 0) (hL : 1 < L)
    (hrough : ∀ p ∈ b.primeFactorsList, L ≤ p) (hsize : b ≤ L ^ K) :
    b.primeFactorsList.length ≤ K := by
  have hprod : ∀ T : List ℕ, (∀ p ∈ T, L ≤ p) → L ^ T.length ≤ T.prod := by
    intro T
    induction T with
    | nil => simp
    | cons p T ih =>
      intro hT
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (hT p (by simp)) (ih (fun q hq => hT q (by simp [hq])))
  apply (Nat.pow_le_pow_iff_right hL).mp
  calc
    L ^ b.primeFactorsList.length ≤ b.primeFactorsList.prod := hprod _ hrough
    _ = b := Nat.prod_primeFactorsList hb
    _ ≤ L ^ K := hsize

/-- The preceding combinatorial estimate with the loss made explicit from a
polynomial size bound and a roughness threshold for the cofactor. -/
theorem divisor_count_le_smooth_of_rough_cofactor {a b X Y L t D : ℕ} {Z : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (haX : a ≤ X)
    (hasmooth : a ∈ Nat.factoredNumbers Y.primesLE) (hZa : Z ^ 2 ≤ (a : ℝ))
    (hL : 1 < L) (hrough : ∀ p ∈ b.primeFactorsList, L ≤ p)
    (hsize : a * b ≤ X ^ D) (hscale : X ≤ L ^ t) :
    (a * b).divisors.card ≤ 2 ^ (t * D + 1) *
      (smoothLargeDivisors (a * b) X Y Z).card := by
  have hbsize : b ≤ L ^ (t * D) := by
    calc
      b ≤ a * b := Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero ha)
      _ ≤ X ^ D := hsize
      _ ≤ (L ^ t) ^ D := Nat.pow_le_pow_left hscale D
      _ = _ := (pow_mul L t D).symm
  have hlen := primeFactorsList_length_le_of_rough hb hL hrough hbsize
  exact (divisor_count_le_smooth_of_factorization ha hb haX hasmooth hZa).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

/-- Locate the first product of a prefix that crosses a cutoff.
This lemma deliberately makes no primality or ordering assumptions. -/
theorem exists_first_prefix_crossing (P : List ℕ) (X a : ℕ)
    (ha : a ≤ X) (hP : X < a * P.prod) :
    ∃ (L : List ℕ) (p : ℕ) (R : List ℕ), P = L ++ p :: R ∧
      a * L.prod ≤ X ∧ X < a * L.prod * p := by
  induction P generalizing a with
  | nil => simp at hP; omega
  | cons q P ih =>
    by_cases hq : X < a * q
    · exact ⟨[], q, P, by simp, by simpa, by simpa⟩
    · have htail : X < (a * q) * P.prod := by simpa only [List.prod_cons, mul_assoc] using hP
      obtain ⟨L, p, R, hL, hX, hcross⟩ := ih (a * q) (by omega) htail
      refine ⟨q :: L, p, R, by simp [hL], ?_, ?_⟩
      · simpa only [List.prod_cons, mul_assoc] using hX
      · simpa only [List.prod_cons, mul_assoc] using hcross

/-- **Ordered prime-prefix cut.** This is an actual existence statement for
every integer larger than the cutoff, not an assumed factorization. -/
theorem exists_prime_prefix_cut {m X : ℕ} (hX : 1 ≤ X) (hm : X < m) :
    ∃ a b p : ℕ, a * b = m ∧ a ≠ 0 ∧ b ≠ 0 ∧ p.Prime ∧ a ≤ X ∧ X < a * p ∧
      a ∈ Nat.factoredNumbers p.primesLE ∧ (∀ q ∈ b.primeFactorsList, p ≤ q) := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨L, p, R, hsplit, hleft, hcross⟩ := exists_first_prefix_crossing m.primeFactorsList X 1 hX
    (by simpa only [one_mul, Nat.prod_primeFactorsList hm0] using hm)
  have hprimeL : ∀ q ∈ L, q.Prime := by
    intro q hq
    apply Nat.prime_of_mem_primeFactorsList
    rw [hsplit]
    exact List.mem_append_left _ hq
  have hprimeR : ∀ q ∈ p :: R, q.Prime := by
    intro q hq
    apply Nat.prime_of_mem_primeFactorsList
    rw [hsplit]
    exact List.mem_append_right _ hq
  have hL0 : L.prod ≠ 0 := List.prod_ne_zero (fun h => (hprimeL 0 h).ne_zero rfl)
  have hR0 : (p :: R).prod ≠ 0 := List.prod_ne_zero (fun h => (hprimeR 0 h).ne_zero rfl)
  have hpermL := Nat.primeFactorsList_unique (n := L.prod) rfl hprimeL
  have hpermR := Nat.primeFactorsList_unique (n := (p :: R).prod) rfl hprimeR
  have hsorted := (Nat.primeFactorsList_sorted m).pairwise
  rw [hsplit, List.pairwise_append] at hsorted
  refine ⟨L.prod, (p :: R).prod, p, ?_, hL0, hR0, hprimeR p (by simp), ?_, ?_, ?_, ?_⟩
  · rw [← List.prod_append, ← hsplit, Nat.prod_primeFactorsList hm0]
  · simpa only [one_mul] using hleft
  · simpa only [one_mul] using hcross
  · refine ⟨hL0, fun q hq => Nat.mem_primesLE.mpr ⟨?_, Nat.prime_of_mem_primeFactorsList hq⟩⟩
    exact hsorted.2.2 q (hpermL.mem_iff.mpr hq) p (by simp)
  · intro q hq
    have hq' := hpermR.mem_iff.mpr hq
    simp only [List.mem_cons] at hq'
    rcases hq' with rfl | hq'
    · exact le_rfl
    · exact (List.pairwise_cons.mp hsorted.2.1).1 q hq'

/-- Short divisors at an outer cutoff, unlike the individual-index cutoff
in `Balanced975Reduction.smallAt`. -/
def shortDivisors (m X : ℕ) : Finset ℕ := m.divisors.filter (· ≤ X)

theorem divisor_count_le_short_of_rough_cofactor {a b X L t D : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (haX : a ≤ X)
    (hL : 1 < L) (hrough : ∀ p ∈ b.primeFactorsList, L ≤ p)
    (hsize : a * b ≤ X ^ D) (hscale : X ≤ L ^ t) :
    (a * b).divisors.card ≤ 2 ^ (t * D) * (shortDivisors (a * b) X).card := by
  have hbsize : b ≤ L ^ (t * D) := by
    calc
      b ≤ a * b := Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero ha)
      _ ≤ X ^ D := hsize
      _ ≤ (L ^ t) ^ D := Nat.pow_le_pow_left hscale D
      _ = _ := (pow_mul L t D).symm
  have hlen := primeFactorsList_length_le_of_rough hb hL hrough hbsize
  have hsub : a.divisors ⊆ shortDivisors (a * b) X := by
    intro d hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors hd).trans (dvd_mul_right _ _), mul_ne_zero ha hb⟩,
      (Nat.divisor_le hd).trans haX⟩
  calc
    _ ≤ a.divisors.card * b.divisors.card := divisor_count_mul_le _ _
    _ ≤ (shortDivisors (a * b) X).card * 2 ^ (t * D) :=
      Nat.mul_le_mul (card_le_card hsub)
        ((divisor_count_le_two_pow_length b).trans (Nat.pow_le_pow_right (by decide) hlen))
    _ = _ := Nat.mul_comm _ _

/-- **Erdős--Tao's pointwise divisor alternative, without exceptional-set
removal.** For `m ≤ X^D`, either short divisors suffice, or large smooth
divisors suffice with loss exponential in `r = floor(log X / log p)`.

The second alternative can have very large `r` when `p` is small. Bounding
that remaining range is genuinely necessary for a full divisor-sum theorem. -/
theorem divisor_count_short_or_smooth {m X D : ℕ} {Z : ℝ}
    (hX : 1 ≤ X) (hsize : m ≤ X ^ D) (hZ : Z ^ 4 ≤ (X : ℝ)) :
    m.divisors.card ≤ 2 ^ (2 * D) * (shortDivisors m X).card ∨
      ∃ p r : ℕ, p.Prime ∧ 2 ≤ r ∧ p ^ r ≤ X ∧ X < p ^ (r + 1) ∧
        m.divisors.card ≤ 2 ^ ((r + 1) * D + 1) * (smoothLargeDivisors m X p Z).card := by
  by_cases hm : m ≤ X
  · left
    have hshort : shortDivisors m X = m.divisors :=
      filter_true_of_mem (fun _ hd => (Nat.divisor_le hd).trans hm)
    rw [hshort]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨a, b, p, hab, ha0, hb0, hp, haX, hcross, hsmooth, hrough⟩ :=
    exists_prime_prefix_cut hX (by omega : X < m)
  by_cases hpX : p ^ 2 ≤ X
  · right
    have hpa : p ≤ a := Nat.le_of_mul_le_mul_right
      ((show p * p ≤ X by simpa only [pow_two] using hpX).trans hcross.le) hp.pos
    have ha2 : X < a * a := hcross.trans_le (Nat.mul_le_mul_left a hpa)
    have hZsq : Z ^ 2 ≤ (a : ℝ) := by
      have ha2r : (X : ℝ) < (a : ℝ) * a := by exact_mod_cast ha2
      have ha0r : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      nlinarith [sq_nonneg Z]
    refine ⟨p, Nat.log p X, hp, (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hpX,
      Nat.pow_log_le_self p (by omega), Nat.lt_pow_succ_log_self hp.one_lt X, ?_⟩
    rw [← hab]
    exact divisor_count_le_smooth_of_rough_cofactor ha0 hb0 haX hsmooth hZsq hp.one_lt hrough
      (hab ▸ hsize) (Nat.lt_pow_succ_log_self hp.one_lt X).le
  · left
    rw [← hab]
    exact divisor_count_le_short_of_rough_cofactor ha0 hb0 haX hp.one_lt hrough
      (hab ▸ hsize) (by omega : X ≤ p ^ 2)

/- ## Averaging the short and smooth divisors of polynomial values -/

/-- The elementary periodic upper bound for a modulus not exceeding the
length of the interval. It includes zero and negative polynomial values. -/
theorem rootRangeCount_le_twice (f : ℤ[X]) {q M : ℕ} (hq : 0 < q) (hqM : q ≤ M) :
    (Root975Transfer.rootRangeCount f q M : ℝ) ≤ 2 * (M : ℝ) * rootWeight f q := by
  have h := (Root975Transfer.rootRangeCount_bounds f q M hq).2
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqMr : (q : ℝ) ≤ M := Nat.cast_le.mpr hqM
  have hr0 : (0 : ℝ) ≤ Root975Transfer.rootCount f q := Nat.cast_nonneg _
  have hr : (Root975Transfer.rootCount f q : ℝ) ≤
      (M : ℝ) * Root975Transfer.rootCount f q / q := by
    apply (le_div_iff₀ hqr).mpr
    nlinarith [mul_le_mul_of_nonneg_right hqMr hr0]
  change (Root975Transfer.rootRangeCount f q M : ℝ) ≤
    2 * (M : ℝ) * ((Root975Transfer.rootCount f q : ℝ) / q)
  simp only [mul_div_assoc] at h hr
  nlinarith

/-- **Finite divisor switching with root weights.** For any collection of
positive moduli at most `M`, the divisor incidence sum on `0 ≤ n < M` is
at most `2 M` times their root-weighted harmonic mass. -/
theorem sum_divisors_from_moduli_le (f : ℤ[X]) (M : ℕ) (T : Finset ℕ)
    (hT : T ⊆ Icc 1 M) :
    (∑ n ∈ range M, (((f.eval (n : ℤ)).natAbs.divisors ∩ T).card : ℝ)) ≤
      2 * (M : ℝ) * ∑ q ∈ T, rootWeight f q := by
  calc
    _ ≤ ∑ n ∈ range M, ∑ q ∈ T, if (q : ℤ) ∣ f.eval (n : ℤ) then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro n _
      have heq : (((f.eval (n : ℤ)).natAbs.divisors ∩ T).card : ℝ) =
          ∑ q ∈ T, if q ∈ (f.eval (n : ℤ)).natAbs.divisors then (1 : ℝ) else 0 := by
        rw [sum_boole]
        congr 2
        ext q
        simp only [mem_inter, mem_filter, and_comm]
      rw [heq]
      apply sum_le_sum
      intro q _
      by_cases hq : q ∈ (f.eval (n : ℤ)).natAbs.divisors
      · have hd : (q : ℤ) ∣ f.eval (n : ℤ) := Int.natCast_dvd.mpr (Nat.dvd_of_mem_divisors hq)
        simp [hq, hd]
      · simp only [if_neg hq]
        split_ifs <;> norm_num
    _ = ∑ q ∈ T, (Root975Transfer.rootRangeCount f q M : ℝ) := by
      rw [sum_comm]
      simp only [sum_boole, Root975Transfer.rootRangeCount]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro q hq
      obtain ⟨hq0, hqM⟩ := mem_Icc.mp (hT hq)
      exact rootRangeCount_le_twice f hq0 hqM

/-- The exact bridge between literal divisors and the smooth-modulus set. -/
theorem smoothLargeDivisors_eq_inter (m X Y : ℕ) (Z : ℝ) :
    smoothLargeDivisors m X Y Z = m.divisors ∩
      (Icc 1 X).filter (fun d => d ∈ Nat.factoredNumbers Y.primesLE ∧ Z ≤ (d : ℝ)) := by
  ext d
  simp only [smoothLargeDivisors, mem_filter, mem_inter, mem_Icc]
  constructor
  · rintro ⟨hd, hdX, hsm, hZd⟩
    exact ⟨hd, ⟨Nat.pos_of_mem_divisors hd, hdX⟩, hsm, hZd⟩
  · rintro ⟨hd, ⟨_, hdX⟩, hsm, hZd⟩
    exact ⟨hd, hdX, hsm, hZd⟩

theorem shortDivisors_eq_inter (m X : ℕ) : shortDivisors m X = m.divisors ∩ Icc 1 X := by
  ext d
  simp only [shortDivisors, mem_filter, mem_inter, mem_Icc]
  exact ⟨fun ⟨hd, hdX⟩ => ⟨hd, Nat.pos_of_mem_divisors hd, hdX⟩,
    fun ⟨hd, _, hdX⟩ => ⟨hd, hdX⟩⟩

/-- Short-divisor contribution with an outer cutoff `X` and indices `n ≤ N`. -/
def shortDivisorSum (f : ℤ[X]) (N X : ℕ) : ℝ :=
  ∑ n ∈ range (N + 1), ((shortDivisors (f.eval (n : ℤ)).natAbs X).card : ℝ)

/-- Large-smooth-divisor contribution with indices `n ≤ N`. -/
def smoothDivisorSum (f : ℤ[X]) (N X Y : ℕ) (Z : ℝ) : ℝ :=
  ∑ n ∈ range (N + 1), ((smoothLargeDivisors (f.eval (n : ℤ)).natAbs X Y Z).card : ℝ)

theorem shortDivisorSum_le (f : ℤ[X]) (N X : ℕ) (hX : X ≤ N + 1) :
    shortDivisorSum f N X ≤ 2 * ((N : ℝ) + 1) * Root975Transfer.rootHarmonic f X := by
  unfold shortDivisorSum
  simp_rw [shortDivisors_eq_inter]
  simpa only [Nat.cast_add, Nat.cast_one, ← harmonicMass_rootWeight, harmonicMass] using
    sum_divisors_from_moduli_le f (N + 1) (Icc 1 X) (Icc_subset_Icc_right hX)

theorem smoothDivisorSum_le (f : ℤ[X]) (N X Y : ℕ) (Z : ℝ) (hX : X ≤ N + 1) :
    smoothDivisorSum f N X Y Z ≤ 2 * ((N : ℝ) + 1) * friableRootSum f X Y Z := by
  unfold smoothDivisorSum
  simp_rw [smoothLargeDivisors_eq_inter]
  simpa only [Nat.cast_add, Nat.cast_one, friableRootSum, smoothTailMass] using
    sum_divisors_from_moduli_le f (N + 1) _
      ((filter_subset _ _).trans (Icc_subset_Icc_right hX))

/-- The entire short-plus-smooth expression that arises *after* a divisor
classification has been made. This is not defined to be the full divisor sum. -/
def shortSmoothMajorant (f : ℤ[X]) (A : ℝ) (N : ℕ) (I : Finset ℕ)
    (Y : ℕ → ℕ) (Z : ℕ → ℝ) : ℝ :=
  shortDivisorSum f N N + ∑ r ∈ I, A ^ r * smoothDivisorSum f N N (Y r) (Z r)

/-- **The short-plus-smooth sieve bound in polynomial-value form.**
The constant is independent of the number and locations of the bands. -/
theorem exists_shortSmoothMajorant_le_rootHarmonic (f : ℤ[X]) (hf : Irreducible f)
    (hd : 1 ≤ f.natDegree) (A : ℝ) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (I : Finset ℕ) (Y : ℕ → ℕ) (Z : ℕ → ℝ),
      (∀ r ∈ I, r ≤ Y r ∧ 1 ≤ Real.log (Y r : ℝ) ∧ 0 < Z r ∧
        ((r : ℝ) / 4) * Real.log (Y r : ℝ) ≤ Real.log (Z r)) →
      shortSmoothMajorant f A N I Y Z ≤
        K * ((N : ℝ) + 1) * Root975Transfer.rootHarmonic f N := by
  obtain ⟨K, hK, hbound⟩ := exists_summed_friableRootSum_bound f hf hd A hA
  refine ⟨2 + 2 * K, by positivity, fun N I Y Z hcond => ?_⟩
  have hn : N ≤ N + 1 := by omega
  have htwon : 0 ≤ 2 * ((N : ℝ) + 1) := by positivity
  unfold shortSmoothMajorant
  calc
    _ ≤ 2 * ((N : ℝ) + 1) * Root975Transfer.rootHarmonic f N +
        ∑ r ∈ I, A ^ r * (2 * ((N : ℝ) + 1) * friableRootSum f N (Y r) (Z r)) := by
      apply add_le_add (shortDivisorSum_le f N N hn)
      exact sum_le_sum (fun r _ =>
        mul_le_mul_of_nonneg_left (smoothDivisorSum_le f N N (Y r) (Z r) hn) (pow_nonneg hA r))
    _ = 2 * ((N : ℝ) + 1) * Root975Transfer.rootHarmonic f N +
        2 * ((N : ℝ) + 1) * (∑ r ∈ I, A ^ r * friableRootSum f N (Y r) (Z r)) := by
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intro r _
      ring
    _ ≤ 2 * ((N : ℝ) + 1) * Root975Transfer.rootHarmonic f N +
        2 * ((N : ℝ) + 1) * (K * Root975Transfer.rootHarmonic f N) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (hbound N I Y Z hcond) htwon) _
    _ = _ := by ring

/-- **An actual `N log N` upper bound for the short-plus-smooth majorant**
for all irreducible positive-degree integer polynomials. The already proved
root mean is used here, rather than re-proved or postulated. -/
theorem exists_shortSmoothMajorant_upper (f : ℤ[X]) (hf : Irreducible f)
    (hd : 1 ≤ f.natDegree) (A : ℝ) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (I : Finset ℕ) (Y : ℕ → ℕ) (Z : ℕ → ℝ),
      (∀ r ∈ I, r ≤ Y r ∧ 1 ≤ Real.log (Y r : ℝ) ∧ 0 < Z r ∧
        ((r : ℝ) / 4) * Real.log (Y r : ℝ) ≤ Real.log (Z r)) →
      shortSmoothMajorant f A N I Y Z ≤ K * (N : ℝ) * Real.log (N : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := exists_shortSmoothMajorant_le_rootHarmonic f hf hd A hA
  obtain ⟨L, hL, hmean⟩ := Root975Complete.exists_positive_meanRootCount f hf hd
  have hlim := Root975Transfer.rootHarmonicAsymptotic_of_meanRootCount f L hmean
  have hlarge : ∀ᶠ N : ℕ in atTop,
      Root975Transfer.rootHarmonic f N / Real.log (N : ℝ) < L + 1 :=
    hlim.eventually (Iio_mem_nhds (by linarith : L < L + 1))
  refine ⟨2 * K * (L + 1), by positivity, ?_⟩
  filter_upwards [hlarge, eventually_ge_atTop 2] with N hN hN2
  intro I Y Z hcond
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hH : Root975Transfer.rootHarmonic f N ≤ (L + 1) * Real.log (N : ℝ) :=
    ((div_lt_iff₀ hlog).mp hN).le
  calc
    _ ≤ K * ((N : ℝ) + 1) * Root975Transfer.rootHarmonic f N := hbound N I Y Z hcond
    _ ≤ K * ((N : ℝ) + 1) * ((L + 1) * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    _ ≤ K * (2 * (N : ℝ)) * ((L + 1) * Real.log (N : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hK.le
    _ = _ := by ring

end Erdos975Upper
