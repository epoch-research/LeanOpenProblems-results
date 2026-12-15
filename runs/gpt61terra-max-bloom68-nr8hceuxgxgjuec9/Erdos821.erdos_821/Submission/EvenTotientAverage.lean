import Submission.SharperTotientAverage
import Submission.OptimalChebyshevBridge

/-!
# Reciprocal totients on even integers

We isolate the Euler factor at `2` in the exact squarefree-divisor identity.
Writing `n = 2^a m` with `m` odd shows that `1 / φ(2n)` is the convolution
of the *odd* squarefree coefficient with the reciprocal harmonic function.
Thus the even sum up to `M` is controlled by `H_{⌊M/2⌋}`, not merely `H_M`.
The odd coefficient sum is at most two thirds of the existing global Euler
product bound, giving the explicit constant `19971/15000 = 1.3314`.

For the sieve application, odd cofactors contribute only the `q = 2`
exception.  Summing this error separately and combining the even mean with
the unconditional hyperbola sieve and elementary Chebyshev bound improves
the fixed-power result.  No admitted assertion from `Spec.lean` is used.
-/

namespace Erdos821.EvenTotientAverage

open Finset Nat ArithmeticFunction
open Erdos821.SharperTotientAverage
open scoped ArithmeticFunction.zeta

set_option maxHeartbeats 1000000

/-- The exact squarefree coefficient with the even indices removed. -/
noncomputable def oddCoefficient : ArithmeticFunction ℝ :=
  ⟨fun n => if Odd n then squarefreeCoefficient n else 0, by simp⟩

@[simp] theorem oddCoefficient_apply (n : ℕ) :
    oddCoefficient n = if Odd n then squarefreeCoefficient n else 0 := rfl

theorem oddCoefficient_nonneg (n : ℕ) : 0 ≤ oddCoefficient n := by
  rw [oddCoefficient_apply]
  split_ifs
  · exact squarefreeCoefficient_nonneg n
  · exact le_rfl

theorem oddCoefficient_multiplicative : oddCoefficient.IsMultiplicative := by
  constructor
  · simp [oddCoefficient_apply, squarefreeCoefficient_multiplicative.map_one]
  · intro m n hmn
    simp only [oddCoefficient_apply, Nat.odd_mul,
      squarefreeCoefficient_multiplicative.map_mul_of_coprime hmn]
    split_ifs <;> simp_all

theorem reciprocalNat_multiplicative : reciprocalNat.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.natCast.pdiv
    ArithmeticFunction.isMultiplicative_id.natCast

/-- Odd inputs see exactly the same divisor convolution as the full coefficient. -/
theorem odd_convolution_of_odd (m : ℕ) (hm : Odd m) :
    (oddCoefficient * reciprocalNat) m = 1 / (m.totient : ℝ) := by
  rw [reciprocal_totient_eq_convolution]
  simp only [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => oddCoefficient a * reciprocalNat b),
    Nat.sum_divisorsAntidiagonal (fun a b => squarefreeCoefficient a * reciprocalNat b)]
  apply Finset.sum_congr rfl
  intro d hd
  simp [oddCoefficient_apply, hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd)]

/-- The only odd divisor of a power of two is one. -/
theorem odd_convolution_two_pow (a : ℕ) :
    (oddCoefficient * reciprocalNat) (2 ^ a) = 1 / (2 : ℝ) ^ a := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d m => oddCoefficient d * reciprocalNat m),
    Nat.sum_divisors_prime_pow Nat.prime_two]
  rw [Finset.sum_eq_single 0]
  · simp [oddCoefficient_apply, reciprocalNat_apply,
      squarefreeCoefficient_multiplicative.map_one]
  · intro j hj hj0
    have heven : Even (2 ^ j) := Nat.even_pow.mpr ⟨by norm_num, hj0⟩
    have hnodd : ¬ Odd (2 ^ j) := by
      intro h
      exact (Nat.not_even_iff_odd.mpr h) heven
    simp [oddCoefficient_apply, hnodd]
  · simp

/-- Isolating the power of two in `n = 2^a m` gives the exact even-index
convolution identity.  At zero all arithmetic functions use their zero value. -/
theorem reciprocal_totient_two_mul_eq_convolution (n : ℕ) :
    1 / ((2 * n).totient : ℝ) = (oddCoefficient * reciprocalNat) n := by
  by_cases hn : n = 0
  · simp [hn]
  · obtain ⟨a, m, hm, heq⟩ := Nat.exists_eq_two_pow_mul_odd hn
    subst n
    have hphi : (2 * (2 ^ a * m)).totient = 2 ^ a * m.totient := by
      have heq : 2 * (2 ^ a * m) = 2 ^ (a + 1) * m := by rw [pow_succ]; ring
      rw [heq, Nat.totient_mul (hm.coprime_two_left.pow_left (a + 1)),
        Nat.totient_prime_pow_succ Nat.prime_two]
      simp
    rw [(oddCoefficient_multiplicative.mul reciprocalNat_multiplicative).map_mul_of_coprime
      (hm.coprime_two_left.pow_left a), odd_convolution_two_pow,
      odd_convolution_of_odd m hm, hphi]
    simp [Nat.cast_mul, Nat.cast_pow, one_div, mul_inv_rev, mul_comm]

/-- Even numbers in `(0,M]` are exactly the doubles of `(0,⌊M/2⌋]`. -/
theorem even_filter_Ioc_eq_image (M : ℕ) :
    (Finset.Ioc 0 M).filter Even = (Finset.Ioc 0 (M / 2)).image (fun n => 2 * n) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hk0, hkM⟩, hk⟩
    refine ⟨k / 2, ⟨?_, Nat.div_le_div_right hkM⟩, Nat.two_mul_div_two_of_even hk⟩
    have h := Nat.two_mul_div_two_of_even hk
    omega
  · rintro ⟨n, ⟨hn0, hnM⟩, rfl⟩
    refine ⟨⟨by omega, ?_⟩, even_two_mul n⟩
    have h := Nat.mul_div_le M 2
    omega

/-- Reindexing an even sum by halving its index. -/
theorem sum_even_eq_sum_half (M : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ (Finset.Ioc 0 M).filter Even, f k) =
      ∑ n ∈ Finset.Ioc 0 (M / 2), f (2 * n) := by
  rw [even_filter_Ioc_eq_image, Finset.sum_image]
  intro a ha b hb hab
  change 2 * a = 2 * b at hab
  omega

/-- The coefficient's local factor at two is exactly `1/2` on odd inputs. -/
theorem coefficient_two_mul_of_odd (n : ℕ) (hn : Odd n) :
    squarefreeCoefficient (2 * n) = (1 / 2 : ℝ) * squarefreeCoefficient n := by
  rw [squarefreeCoefficient_multiplicative.map_mul_of_coprime hn.coprime_two_left,
    squarefreeCoefficient_prime Nat.prime_two]
  norm_num

/-- Removing the Euler factor `1 + 1/2` from the full coefficient sum.
We include every odd `d ≤ M` and its distinct double in the full sum up to
`2M`; positivity handles all other coefficients. -/
theorem odd_coefficient_sum_le_19971_div_15000 (M : ℕ) :
    (∑ d ∈ Finset.Ioc 0 M, oddCoefficient d) ≤ (19971 / 15000 : ℝ) := by
  classical
  let S : Finset ℕ := (Finset.Ioc 0 M).filter Odd
  let T : Finset ℕ := S.image (fun d => 2 * d)
  have hdisjoint : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro k hkS hkT
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hkT
    have hkodd : Odd (2 * d) := (Finset.mem_filter.mp hkS).2
    exact (Nat.not_even_iff_odd.mpr hkodd) (even_two_mul d)
  have hsubset : S ∪ T ⊆ Finset.Ioc 0 (2 * M) := by
    intro k hk
    rcases Finset.mem_union.mp hk with hkS | hkT
    · have hk := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hkS).1)
      exact Finset.mem_Ioc.mpr ⟨hk.1, by omega⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hkT
      have hd := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1)
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hT : (∑ d ∈ T, squarefreeCoefficient d) =
      (1 / 2 : ℝ) * ∑ d ∈ S, squarefreeCoefficient d := by
    dsimp [T]
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      exact coefficient_two_mul_of_odd d (Finset.mem_filter.mp hd).2
    · intro a ha b hb hab
      change 2 * a = 2 * b at hab
      omega
  have htotal : (∑ d ∈ S, squarefreeCoefficient d) +
      (∑ d ∈ T, squarefreeCoefficient d) ≤ (19971 / 10000 : ℝ) := by
    calc
      _ = ∑ d ∈ S ∪ T, squarefreeCoefficient d := (Finset.sum_union hdisjoint).symm
      _ ≤ ∑ d ∈ Finset.Ioc 0 (2 * M), squarefreeCoefficient d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset
          (fun d _ _ => squarefreeCoefficient_nonneg d)
      _ ≤ (19971 / 10000 : ℝ) := coefficient_sum_le_19971_div_10000 (2 * M)
  have hodd : (∑ d ∈ Finset.Ioc 0 M, oddCoefficient d) =
      ∑ d ∈ S, squarefreeCoefficient d := by
    dsimp [S]
    rw [Finset.sum_filter]
  rw [hT] at htotal
  rw [hodd]
  linarith

/-- Exact finite identity: the reciprocal totients at even indices are a
convolution of the odd squarefree coefficient and the harmonic kernel. -/
theorem sum_even_reciprocal_totient_eq_convolution_sum (M : ℕ) :
    (∑ k ∈ (Finset.Ioc 0 M).filter Even, 1 / (k.totient : ℝ)) =
      ∑ d ∈ Finset.Ioc 0 (M / 2), oddCoefficient d *
        ∑ m ∈ Finset.Ioc 0 ((M / 2) / d), 1 / (m : ℝ) := by
  rw [sum_even_eq_sum_half]
  calc
    _ = ∑ n ∈ Finset.Ioc 0 (M / 2), (oddCoefficient * reciprocalNat) n := by
      apply Finset.sum_congr rfl
      intro n hn
      exact reciprocal_totient_two_mul_eq_convolution n
    _ = _ := by
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      simp only [reciprocalNat_apply]

/-- The same exact finite identity with the squarefree Möbius coefficient
and harmonic numbers written explicitly. -/
theorem sum_even_reciprocal_totient_eq_odd_moebius_harmonic (M : ℕ) :
    (∑ k ∈ (Finset.Ioc 0 M).filter Even, 1 / (k.totient : ℝ)) =
      ∑ d ∈ (Finset.Ioc 0 (M / 2)).filter Odd,
        ((ArithmeticFunction.moebius d : ℝ) ^ 2 /
          ((d : ℝ) * (d.totient : ℝ))) * (harmonic (M / (2 * d)) : ℝ) := by
  rw [sum_even_reciprocal_totient_eq_convolution_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : Odd d
  · simp only [oddCoefficient_apply, if_pos h, squarefreeCoefficient_eq,
      harmonic_eq_reciprocal_sum, Nat.div_div_eq_div_mul]
  · simp [oddCoefficient_apply, h]

/-- A uniform bound with the exact odd squarefree coefficient sum and the
improved harmonic cutoff `M/2`. -/
theorem sum_even_reciprocal_totient_le_odd_coefficient_harmonic (M : ℕ) :
    (∑ k ∈ (Finset.Ioc 0 M).filter Even, 1 / (k.totient : ℝ)) ≤
      (∑ d ∈ Finset.Ioc 0 (M / 2), oddCoefficient d) *
        (harmonic (M / 2) : ℝ) := by
  let H : ℝ := ∑ m ∈ Finset.Ioc 0 (M / 2), 1 / (m : ℝ)
  have hH : H = (harmonic (M / 2) : ℝ) := (harmonic_eq_reciprocal_sum _).symm
  rw [sum_even_reciprocal_totient_eq_convolution_sum]
  calc
    _ ≤ ∑ d ∈ Finset.Ioc 0 (M / 2), oddCoefficient d * H := by
      apply Finset.sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (oddCoefficient_nonneg d)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.Ioc_subset_Ioc_right (Nat.div_le_self (M / 2) d)
      · intro i _ _; positivity
    _ = (∑ d ∈ Finset.Ioc 0 (M / 2), oddCoefficient d) * H :=
      (Finset.sum_mul ..).symm
    _ = _ := by rw [hH]

/-- Main bound, including `M=0` and `M=1`: the coefficient is `1.3314` and
we retain the sharper harmonic cutoff `⌊M/2⌋`. -/
theorem sum_even_reciprocal_totient_le_19971_div_15000_harmonic (M : ℕ) :
    (∑ k ∈ (Finset.Ioc 0 M).filter Even, 1 / (k.totient : ℝ)) ≤
      (19971 / 15000 : ℝ) * (harmonic (M / 2) : ℝ) := by
  exact (sum_even_reciprocal_totient_le_odd_coefficient_harmonic M).trans
    (mul_le_mul_of_nonneg_right (odd_coefficient_sum_le_19971_div_15000 (M / 2))
      (harmonic_nonneg_real (M / 2)))

/-- A logarithmic version retaining the improved cutoff `⌊M/2⌋`. -/
theorem sum_even_reciprocal_totient_le_19971_div_15000_log_half (M : ℕ) :
    (∑ k ∈ (Finset.Ioc 0 M).filter Even, 1 / (k.totient : ℝ)) ≤
      (19971 / 15000 : ℝ) * (1 + Real.log ((M / 2 : ℕ) : ℝ)) := by
  exact (sum_even_reciprocal_totient_le_19971_div_15000_harmonic M).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log (M / 2)) (by norm_num))

/-- The same bound with the original harmonic cutoff `M`. -/
theorem sum_even_reciprocal_totient_le_19971_div_15000_harmonic_full (M : ℕ) :
    (∑ k ∈ (Finset.Ioc 0 M).filter Even, 1 / (k.totient : ℝ)) ≤
      (19971 / 15000 : ℝ) * (harmonic M : ℝ) := by
  apply (sum_even_reciprocal_totient_le_19971_div_15000_harmonic M).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [harmonic_eq_reciprocal_sum, harmonic_eq_reciprocal_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ioc_subset_Ioc_right (Nat.div_le_self M 2)) (fun i _ _ => by positivity)

/-- The requested logarithmic form, with coefficient `1.3314`. -/
theorem sum_even_reciprocal_totient_le_19971_div_15000 (M : ℕ) :
    (∑ k ∈ (Finset.Ioc 0 M).filter Even, 1 / (k.totient : ℝ)) ≤
      (19971 / 15000 : ℝ) * (1 + Real.log M) := by
  exact (sum_even_reciprocal_totient_le_19971_div_15000_harmonic_full M).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M) (by norm_num))

/-- A convenient round upper bound of `1.35 * (1 + log M)`. -/
theorem sum_even_reciprocal_totient_le_135_div_100 (M : ℕ) :
    (∑ k ∈ (Finset.Ioc 0 M).filter Even, 1 / (k.totient : ℝ)) ≤
      (135 / 100 : ℝ) * (1 + Real.log M) := by
  apply (sum_even_reciprocal_totient_le_19971_div_15000_harmonic_full M).trans
  calc
    _ ≤ (135 / 100 : ℝ) * (harmonic M : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (harmonic_nonneg_real M)
    _ ≤ (135 / 100 : ℝ) * (1 + Real.log M) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M) (by norm_num)

open Filter
open Erdos821Necessary Erdos821.PrimePairBridge
open Erdos821.QuantitativePigeonhole Erdos821.QuantitativeFixedPower

/-- A logarithmic mean hypothesis only for even cofactors. -/
def EvenReciprocalTotientMeanBound (B : ℝ) : Prop :=
  ∀ M : ℕ, (∑ k ∈ (Finset.Ioc 0 M).filter Even, 1 / (k.totient : ℝ)) ≤
    B * (1 + Real.log M)

/-- The exact local-factor argument supplies `B = 1.3314`. -/
theorem even_mean_bound_19971_div_15000 :
    EvenReciprocalTotientMeanBound (19971 / 15000) :=
  sum_even_reciprocal_totient_le_19971_div_15000

/-- Summing the odd-cofactor exceptions costs at most one for each cofactor,
independently of the sieve and of `X`. -/
theorem sum_odd_primePairs_card_le (X M : ℕ) :
    (∑ k ∈ (Finset.Ioc 0 M).filter Odd, (primePairs X k).card) ≤ M := by
  calc
    _ ≤ ∑ k ∈ (Finset.Ioc 0 M).filter Odd, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro k hk
      exact Erdos821.PairSieve.primePairs_odd_card_le_one X k
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).1
        (Finset.mem_filter.mp hk).2
    _ ≤ ∑ k ∈ Finset.Ioc 0 M, (1 : ℕ) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = M := by simp

/-- At the cofactor cutoff `⌊X^δ⌋`, all odd exceptions together contribute
at most `X^δ`, for arbitrary real `δ`. -/
theorem sum_odd_primePairs_card_le_rpow (X : ℕ) (δ : ℝ) :
    ((∑ k ∈ (Finset.Ioc 0 ⌊(X : ℝ) ^ δ⌋₊).filter Odd,
      (primePairs X k).card : ℕ) : ℝ) ≤ (X : ℝ) ^ δ := by
  calc
    _ ≤ (⌊(X : ℝ) ^ δ⌋₊ : ℝ) := by
      exact_mod_cast sum_odd_primePairs_card_le X ⌊(X : ℝ) ^ δ⌋₊
    _ ≤ (X : ℝ) ^ δ := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) δ)

/-- Finite bad-prime estimate for any even-cofactor mean and any pointwise
sieve estimate on even cofactors.  The odd `q=2` exceptions are absorbed
into the same `M * sqrt X` remainder, since `X ≥ 1`. -/
theorem bad_le_of_even_pair_bounds_with_mean (X : ℕ) (δ C B : ℝ) (hX : 1 ≤ X)
    (hδ : δ ≤ 1 / 4) (hC : 0 ≤ C) (hmean : EvenReciprocalTotientMeanBound B)
    (hSieve : ∀ k ∈ Finset.Ioc 0 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊, Even k →
      ((primePairs X k).card : ℝ) ≤
        (C * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) +
          (X : ℝ) ^ (1 / 2 : ℝ)) :
    let M := ⌊(X : ℝ) ^ δ⌋₊
    ((badPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) ≤
      (C * X / (Real.log X) ^ 2) * (B * (1 + Real.log M)) +
        (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
  let Y : ℕ := ⌊(X : ℝ) ^ (1 - δ)⌋₊
  let M : ℕ := ⌊(X : ℝ) ^ δ⌋₊
  let Q : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hco : X / (Y + 1) ≤ M := cofactor_bound X δ hX
  have hM : M ≤ Q := by
    apply Nat.floor_mono
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast hX
    · exact hδ
  have hsub : Finset.Ioc 0 (X / (Y + 1)) ⊆ Finset.Ioc 0 M :=
    Finset.Ioc_subset_Ioc_right hco
  have hbadnat : (badPrimes X Y).card ≤ ∑ k ∈ Finset.Ioc 0 M, (primePairs X k).card :=
    (bad_card_le_pair_sum X Y).trans (Finset.sum_le_sum_of_subset hsub)
  have hbad : ((badPrimes X Y).card : ℝ) ≤
      ∑ k ∈ Finset.Ioc 0 M, ((primePairs X k).card : ℝ) := by
    exact_mod_cast hbadnat
  have hfront : 0 ≤ C * X / (Real.log X) ^ 2 := by positivity
  have hsqrt : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    apply Real.one_le_rpow
    · exact_mod_cast hX
    · norm_num
  change ((badPrimes X Y).card : ℝ) ≤ _
  calc
    _ ≤ ∑ k ∈ Finset.Ioc 0 M, ((primePairs X k).card : ℝ) := hbad
    _ ≤ ∑ k ∈ Finset.Ioc 0 M,
        ((C * X / (Real.log X) ^ 2) *
          (if Even k then 1 / (k.totient : ℝ) else 0) +
          (X : ℝ) ^ (1 / 2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      rcases Nat.even_or_odd k with heven | hodd
      · simpa [heven] using hSieve k ((Finset.Ioc_subset_Ioc_right hM) hk) heven
      · have hcard : ((primePairs X k).card : ℝ) ≤ 1 := by
          exact_mod_cast Erdos821.PairSieve.primePairs_odd_card_le_one X k
            (Finset.mem_Ioc.mp hk).1 hodd
        have hneven : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
        simpa [hneven] using hcard.trans hsqrt
    _ = (C * X / (Real.log X) ^ 2) *
        (∑ k ∈ (Finset.Ioc 0 M).filter Even, 1 / (k.totient : ℝ)) +
        (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
        Finset.sum_const, Nat.card_Ioc]
      simp [nsmul_eq_mul]
    _ ≤ (C * X / (Real.log X) ^ 2) * (B * (1 + Real.log M)) +
        (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
      add_le_add_left (mul_le_mul_of_nonneg_left (hmean M) hfront) _

/-- A pair-sieve estimate required only at even cofactors. -/
def EvenPairSieveBound (C : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ k ∈ Finset.Ioc 0 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊,
    Even k → ((primePairs X k).card : ℝ) ≤
      (C * X / (Real.log X) ^ 2) * (1 / (k.totient : ℝ)) +
        (X : ℝ) ^ (1 / 2 : ℝ)

/-- The existing unconditional all-cofactor sieve is more than enough. -/
theorem even_pair_sieve_bound_of_pair_sieve_bound (C : ℝ) (H : PairSieveBound C) :
    EvenPairSieveBound C := by
  filter_upwards [H] with X hX
  intro k hk _
  exact hX k hk

/-- For any even mean `B` and even pair-sieve constant `C`, the weighted bad
count is eventually at most `(B*C*δ + ε)X`.  The odd exceptions are absorbed
in the existing `o(X)` sieve error. -/
theorem eventually_bad_weighted_upper_of_even_pair_sieve_with_mean
    (B C δ ε : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hδpos : 0 < δ)
    (hδ : δ ≤ 1 / 4) (hε : 0 < ε) (hmean : EvenReciprocalTotientMeanBound B)
    (H : EvenPairSieveBound C) :
    ∀ᶠ X : ℕ in atTop,
      ((badPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) * Real.log X ≤
        (B * C * δ + ε) * X := by
  filter_upwards [H,
    Erdos821.SharperSieveBridge.eventually_pair_error_le δ (ε / 2) hδ (by positivity),
    Erdos821.SharperSieveBridge.eventually_div_log_le_mul (B * C) (ε / 2) (by positivity),
    eventually_ge_atTop (2 : ℕ)] with X hS herror hinv hX
  let Y : ℕ := ⌊(X : ℝ) ^ (1 - δ)⌋₊
  let M : ℕ := ⌊(X : ℝ) ^ δ⌋₊
  let L : ℝ := Real.log X
  have hxpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hxone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hLpos : 0 < L := by
    dsimp [L]
    apply Real.log_pos
    exact_mod_cast (show 1 < X by omega)
  have hM1 : 1 ≤ M := by
    dsimp [M]
    apply Nat.le_floor
    simpa using Real.one_le_rpow hxone hδpos.le
  have hMrpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMle : (M : ℝ) ≤ (X : ℝ) ^ δ := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hlogM : Real.log M ≤ δ * L := by
    have h := Real.log_le_log hMrpos hMle
    rw [Real.log_rpow hxpos] at h
    exact h
  have hfront : 0 ≤ C * X / L ^ 2 := by positivity
  have hmain : (C * X / L ^ 2) * (B * (1 + Real.log M)) * L ≤
      (B * C * δ) * X + (B * C * X) / L := by
    have hfactor : B * (1 + Real.log M) ≤ B * (1 + δ * L) := by
      apply mul_le_mul_of_nonneg_left _ hB
      linarith
    calc
      (C * X / L ^ 2) * (B * (1 + Real.log M)) * L ≤
          (C * X / L ^ 2) * (B * (1 + δ * L)) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hfront) hLpos.le
      _ = (B * C * δ) * X + (B * C * X) / L := by
        field_simp [ne_of_gt hLpos]
        ring
  have hbad := bad_le_of_even_pair_bounds_with_mean X δ C B (by omega) hδ hC hmean hS
  change ((badPrimes X Y).card : ℝ) ≤
    (C * X / L ^ 2) * (B * (1 + Real.log M)) +
      (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) at hbad
  change (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * L ≤ (ε / 2) * X at herror
  change (B * C * X) / L ≤ (ε / 2) * X at hinv
  change ((badPrimes X Y).card : ℝ) * L ≤ (B * C * δ + ε) * X
  calc
    _ ≤ (C * X / L ^ 2) * (B * (1 + Real.log M)) * L +
          (M : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * L := by
      simpa only [add_mul] using mul_le_mul_of_nonneg_right hbad hLpos.le
    _ ≤ ((B * C * δ) * X + (B * C * X) / L) + (ε / 2) * X :=
      add_le_add hmain herror
    _ ≤ ((B * C * δ) * X + (ε / 2) * X) + (ε / 2) * X := by
      linarith [hinv]
    _ = (B * C * δ + ε) * X := by ring

/-- Unconditional bad-prime bound with the verified mean `1.3314` and any
sieve constant strictly above `32`. -/
theorem eventually_bad_weighted_upper_of_gt_32
    (C δ ε : ℝ) (hC : 32 < C) (hδpos : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      ((badPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) * Real.log X ≤
        ((19971 / 15000 : ℝ) * C * δ + ε) * X := by
  exact eventually_bad_weighted_upper_of_even_pair_sieve_with_mean
    (19971 / 15000) C δ ε (by norm_num) (by linarith) hδpos hδ hε
    even_mean_bound_19971_div_15000
    (even_pair_sieve_bound_of_pair_sieve_bound C
      (Erdos821.HyperbolaDenominator.pairSieveBound_of_gt_32 C hC))

/-- Any weighted prime-count lower coefficient `P` gives the strict
smooth-prime budget `P - B*C*δ`, using only the even-cofactor mean. -/
theorem eventually_smooth_weighted_lower_of_prime_and_even_pair_bounds
    (P B C δ A : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hδpos : 0 < δ)
    (hδ : δ ≤ 1 / 4) (hbudget : A + B * C * δ < P)
    (hprime : ∀ᶠ X : ℕ in atTop,
      P * X ≤ (X.primesLE.card : ℝ) * Real.log X)
    (hmean : EvenReciprocalTotientMeanBound B) (H : EvenPairSieveBound C) :
    ∀ᶠ X : ℕ in atTop,
      A * X ≤ ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) *
        Real.log X := by
  let ε : ℝ := P - B * C * δ - A
  have hε : 0 < ε := by dsimp [ε]; linarith
  filter_upwards [eventually_bad_weighted_upper_of_even_pair_sieve_with_mean
      B C δ ε hB hC hδpos hδ hε hmean H, hprime] with X hbad hprimes
  let Y : ℕ := ⌊(X : ℝ) ^ (1 - δ)⌋₊
  let L : ℝ := Real.log X
  change ((badPrimes X Y).card : ℝ) * L ≤ (B * C * δ + ε) * X at hbad
  change P * X ≤ (X.primesLE.card : ℝ) * L at hprimes
  change A * X ≤ ((smoothShiftedPrimes X Y).card : ℝ) * L
  have hcount : ((badPrimes X Y).card : ℝ) + (smoothShiftedPrimes X Y).card =
      (X.primesLE.card : ℝ) := by
    exact_mod_cast bad_add_smooth_card X Y
  have hcountscaled := congrArg (fun t : ℝ => t * L) hcount
  rw [add_mul] at hcountscaled
  have hbudget' : (B * C * δ + ε) * X + A * X = P * X := by
    dsimp [ε]
    ring
  linarith

/-- The elementary Chebyshev lower bound supplies every strict smooth-prime
budget below `log 2 - B*C*δ`. -/
theorem eventually_smooth_weighted_lower_of_even_pair_sieve_with_mean
    (B C δ A : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hδpos : 0 < δ)
    (hδ : δ ≤ 1 / 4) (hbudget : A + B * C * δ < Real.log 2)
    (hmean : EvenReciprocalTotientMeanBound B) (H : EvenPairSieveBound C) :
    ∀ᶠ X : ℕ in atTop,
      A * X ≤ ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) *
        Real.log X := by
  let P : ℝ := (A + B * C * δ + Real.log 2) / 2
  have hP : P < Real.log 2 := by dsimp [P]; linarith
  have hbudget' : A + B * C * δ < P := by dsimp [P]; linarith
  exact eventually_smooth_weighted_lower_of_prime_and_even_pair_bounds P B C δ A
    hB hC hδpos hδ hbudget'
    (Erdos821.OptimalChebyshevBridge.eventually_primes_weighted_lower_of_lt_log_two P hP)
    hmean H

/-- The unconditional hyperbola sieve provides every strict limiting budget
below `log 2 - 32*B*δ`; the endpoint `32` is never assumed. -/
theorem eventually_smooth_weighted_lower_of_even_limiting_budget
    (B δ A : ℝ) (hB : 0 < B) (hδpos : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hbudget : A + 32 * B * δ < Real.log 2)
    (hmean : EvenReciprocalTotientMeanBound B) :
    ∀ᶠ X : ℕ in atTop,
      A * X ≤ ((smoothShiftedPrimes X ⌊(X : ℝ) ^ (1 - δ)⌋₊).card : ℝ) *
        Real.log X := by
  obtain ⟨C, hC, hCbudget⟩ :=
    Erdos821.OptimalChebyshevBridge.exists_sieve_constant_for_budget B δ A hB hδpos hbudget
  exact eventually_smooth_weighted_lower_of_even_pair_sieve_with_mean B C δ A hB.le
    (by linarith) hδpos hδ hCbudget hmean
    (even_pair_sieve_bound_of_pair_sieve_bound C
      (Erdos821.HyperbolaDenominator.pairSieveBound_of_gt_32 C hC))

/-- Near-linear density of shifted primes at every smoothness gap strictly
below `log 2 / (32*B)` when `B` bounds the even mean. -/
theorem fixedThetaSmoothDensity_of_even_mean_gap
    (B δ : ℝ) (hB : 1 ≤ B) (hmean : EvenReciprocalTotientMeanBound B)
    (hδ : 0 < δ) (hgap : δ < Real.log 2 / (32 * B)) :
    FixedThetaSmoothDensity (1 - δ) := by
  have hBpos : 0 < B := by linarith
  have hsmall : δ < 1 / 4 := hgap.trans
    (Erdos821.OptimalChebyshevBridge.mean_gap_lt_quarter B hB)
  have hbudget : 32 * B * δ < Real.log 2 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * B)).mp hgap
    nlinarith
  let A : ℝ := (Real.log 2 - 32 * B * δ) / 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hAbudget : A + 32 * B * δ < Real.log 2 := by dsimp [A]; linarith
  have hweighted := eventually_smooth_weighted_lower_of_even_limiting_budget
    B δ A hBpos hδ hsmall.le hAbudget hmean
  exact fixed_theta_density_of_eventually_weighted (1 - δ) A (by linarith) hA hweighted

/-- General fixed-exponent consequence of any verified even mean.  The
endpoint is strict, and no all-epsilon claim is made. -/
theorem infinitely_many_g_gt_power_of_even_mean_bound
    (B c : ℝ) (hB : 1 ≤ B) (hmean : EvenReciprocalTotientMeanBound B)
    (hc : c < Real.log 2 / (32 * B)) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  have hBpos : 0 < B := by linarith
  let T : ℝ := Real.log 2 / (32 * B)
  let δ : ℝ := (max c 0 + T) / 2
  have hT : 0 < T := by dsimp [T]; positivity
  have hmax : max c 0 < T := max_lt hc hT
  have hδpos : 0 < δ := by dsimp [δ]; linarith [le_max_right c 0]
  have hδgap : δ < T := by dsimp [δ]; linarith
  have hcδ : c < δ := by dsimp [δ]; linarith [le_max_left c 0]
  have hδsmall : δ < 1 / 4 := hδgap.trans
    (Erdos821.OptimalChebyshevBridge.mean_gap_lt_quarter B hB)
  apply infinitely_many_g_gt_power_of_fixed_smooth_density
    (1 - δ) c (by linarith) (by linarith) (by linarith)
  exact fixedThetaSmoothDensity_of_even_mean_gap B δ hB hmean hδpos hδgap

/-- The improved explicit Chebyshev/hyperbola threshold, about `0.016269`.
All exponents strictly below it occur infinitely often. -/
theorem infinitely_many_g_gt_power_below_even_bound (c : ℝ)
    (hc : c < Real.log 2 / (32 * (19971 / 15000))) :
    {n : ℕ | (n : ℝ) ^ c < (Erdos821.g n : ℝ)}.Infinite := by
  exact infinitely_many_g_gt_power_of_even_mean_bound (19971 / 15000) c (by norm_num)
    even_mean_bound_19971_div_15000 hc

/-- A simple rational below the improved threshold. -/
theorem one_over_62_lt_even_bound :
    (1 / 62 : ℝ) < Real.log 2 / (32 * (19971 / 15000)) := by
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 32 * (19971 / 15000))).2
  have h := Real.log_two_gt_d9
  norm_num at *
  linarith

/-- Explicitly, infinitely many inverse-totient fibers have size exceeding
`n^(1/62)`.  This is a partial fixed-power result, not the original endpoint. -/
theorem infinitely_many_g_gt_power_one_over_62 :
    {n : ℕ | (n : ℝ) ^ (1 / (62 : ℝ)) < (Erdos821.g n : ℝ)}.Infinite :=
  infinitely_many_g_gt_power_below_even_bound _ one_over_62_lt_even_bound

/-- Original superlevel notation, restricted to the range supplied here. -/
theorem original_superlevel_infinite_of_epsilon_gt_even_bound (ε : ℝ)
    (hε : 1 - Real.log 2 / (32 * (19971 / 15000)) < ε) :
    {n : ℕ | (Erdos821.g n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite :=
  infinitely_many_g_gt_power_below_even_bound (1 - ε) (by linarith)

#print axioms reciprocal_totient_two_mul_eq_convolution
#print axioms odd_coefficient_sum_le_19971_div_15000
#print axioms sum_even_reciprocal_totient_eq_convolution_sum
#print axioms sum_even_reciprocal_totient_eq_odd_moebius_harmonic
#print axioms sum_even_reciprocal_totient_le_19971_div_15000_harmonic
#print axioms sum_even_reciprocal_totient_le_19971_div_15000_log_half
#print axioms sum_even_reciprocal_totient_le_19971_div_15000
#print axioms sum_even_reciprocal_totient_le_135_div_100
#print axioms sum_odd_primePairs_card_le
#print axioms sum_odd_primePairs_card_le_rpow
#print axioms bad_le_of_even_pair_bounds_with_mean
#print axioms eventually_bad_weighted_upper_of_even_pair_sieve_with_mean
#print axioms eventually_bad_weighted_upper_of_gt_32
#print axioms eventually_smooth_weighted_lower_of_prime_and_even_pair_bounds
#print axioms eventually_smooth_weighted_lower_of_even_limiting_budget
#print axioms fixedThetaSmoothDensity_of_even_mean_gap
#print axioms infinitely_many_g_gt_power_of_even_mean_bound
#print axioms infinitely_many_g_gt_power_below_even_bound
#print axioms one_over_62_lt_even_bound
#print axioms infinitely_many_g_gt_power_one_over_62
#print axioms original_superlevel_infinite_of_epsilon_gt_even_bound

end Erdos821.EvenTotientAverage
