import Submission.Maynard.SquarefreeMoment
import Submission.Maynard.SampledRemainders

/-!
# A second moment for the actual multidimensional sieve weights

For fixed dimension, each sampled coefficient is polylogarithmically bounded.
The number of divisor vectors contributing at a translation is bounded by
products of squarefree-divisor counts of the shifted integers.  The elementary
moment estimate in `SquarefreeMoment` then gives a uniform `X` times a fixed
logarithmic power upper bound for the second moment of the *square* sieve
weights.  The exponent is intentionally very large; no almost-prime claim is
made.
-/

open Finset Filter Real UniqueFactorizationMonoid
open scoped BigOperators ArithmeticFunction.omega Topology

namespace Maynard.QuantitativeWeight

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.SampledRemainders
open Maynard.SquarefreeMoment GPY.ScaleBounds GPY.Bridge

/-- A product of nonnegative terms is at most the sum of the corresponding
cardinality-th powers. -/
theorem prod_le_sum_card_pow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∑ i ∈ s, f i ^ s.card := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s f hs
  have hprod : (∏ i ∈ s, f i) ≤ f j ^ s.card := by
    calc
      _ ≤ ∏ _i ∈ s, f j := Finset.prod_le_prod hf (fun i hi => hmax i hi)
      _ = _ := Finset.prod_const _
  have hsingle : f j ^ s.card ≤ ∑ i ∈ s, f i ^ s.card :=
    Finset.single_le_sum (fun i hi => pow_nonneg (hf i hi) _) hj
  exact hprod.trans hsingle

/-- All actually contributing vectors lie in the product of the squarefree
 divisor sets of the shifted integers. -/
theorem contributingVectors_card_le {k : ℕ} (D : Finset (Fin k → ℕ))
    (h : Fin k → ℕ) (n : ℕ) (hn : ∀ i, n + h i ≠ 0)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) :
    ((D.filter (fun d => DividesShifts h d n)).card : ℝ) ≤
      ∏ i : Fin k, (2 : ℝ) ^ ω (n + h i) := by
  classical
  let V := D.filter (fun d => DividesShifts h d n)
  let B := Fintype.piFinset (fun i : Fin k => squarefreeDivisors (n + h i))
  have hsub : V ⊆ B := by
    intro d hd
    have hdD := (Finset.mem_filter.mp hd).1
    have hddiv := (Finset.mem_filter.mp hd).2
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_filter.mpr
    constructor
    · apply Nat.mem_divisors.mpr
      exact ⟨hddiv i, hn i⟩
    · exact (hsq d hdD).squarefree_of_dvd (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  have hcard : V.card ≤ B.card := Finset.card_le_card hsub
  have hB : B.card = ∏ i : Fin k, 2 ^ ω (n + h i) := by
    rw [Fintype.card_piFinset]
    apply Finset.prod_congr rfl
    intro i hi
    exact card_squarefreeDivisors (hn i)
  have hc : ((V.card : ℕ) : ℝ) ≤ ((B.card : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [hB, Nat.cast_prod] at hc
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc

/-- A fourth power of the divisor sum, hence the square of the actual
Selberg square weight, is controlled by one-coordinate factor moments. -/
theorem sieveWeight_sq_le_factorMoments {k : ℕ} (hk : 0 < k)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (n : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hn : ∀ i, n + h i ≠ 0)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i))
    (hcoeff : ∀ d ∈ D, |coeff d| ≤ B) :
    sieveWeight D coeff h n ^ 2 ≤ B ^ 4 *
      ∑ i : Fin k, (((2 ^ (4 * k) : ℕ) : ℝ) ^ ω (n + h i)) := by
  classical
  let V := D.filter (fun d => DividesShifts h d n)
  let f : Fin k → ℝ := fun i => (2 : ℝ) ^ ω (n + h i)
  have hV : ∀ d ∈ V, d ∈ D := fun d hd => (Finset.mem_filter.mp hd).1
  have habs : |divisorSum D coeff h n| ≤ (V.card : ℝ) * B := by
    unfold divisorSum
    rw [← Finset.sum_filter]
    calc
      _ ≤ ∑ d ∈ V, |coeff d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ V, B := Finset.sum_le_sum (fun d hd => hcoeff d (hV d hd))
      _ = _ := by simp
  have hc : (V.card : ℝ) ≤ ∏ i, f i := contributingVectors_card_le D h n hn hsq
  have hf : ∀ i, 0 ≤ f i := fun i => pow_nonneg (by norm_num) _
  have hprod : 0 ≤ ∏ i, f i := Finset.prod_nonneg (fun i hi => hf i)
  have habs' : |divisorSum D coeff h n| ≤ B * ∏ i, f i := by
    have hh := mul_le_mul_of_nonneg_right hc hB
    nlinarith
  have hnonempty : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hp := prod_le_sum_card_pow (Finset.univ : Finset (Fin k)) hnonempty
    (fun i => f i ^ 4) (fun i hi => pow_nonneg (hf i) _)
  have hfactor : (∏ i, f i) ^ 4 ≤
      ∑ i : Fin k, (((2 ^ (4 * k) : ℕ) : ℝ) ^ ω (n + h i)) := by
    rw [← Finset.prod_pow]
    calc
      _ ≤ ∑ i : Fin k, (f i ^ 4) ^ k := by simpa only [Finset.card_univ, Fintype.card_fin] using hp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [f]
        simp only [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
        congr 1
        ring
  calc
    _ = |divisorSum D coeff h n| ^ 4 := by
      simp only [sieveWeight, ← pow_mul, Nat.reduceMul]
      rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ divisorSum D coeff h n ^ 4)]
    _ ≤ (B * ∏ i, f i) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs' _
    _ = B ^ 4 * (∏ i, f i) ^ 4 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hfactor (pow_nonneg hB _)

/-- A translated one-coordinate factor moment in a dyadic range. -/
theorem shifted_factorMoment_sum_le (k X a : ℕ) (_hX : 1 ≤ X) (ha : a ≤ X) :
    (∑ n ∈ Finset.Ioc X (2 * X),
      (((2 ^ (4 * k) : ℕ) : ℝ) ^ ω (n + a))) ≤
        ((3 * X : ℕ) : ℝ) * logScale (3 * X) ^ (2 ^ (4 * k)) := by
  classical
  let b : ℕ := 2 ^ (4 * k)
  let A := Finset.Ioc X (2 * X)
  let g : ℕ → ℕ := fun n => n + a
  have hinj : Set.InjOn g A := by
    intro n hn m hm hnm
    exact Nat.add_right_cancel hnm
  have hsub : A.image g ⊆ Finset.Icc 1 (3 * X) := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
    have hn' := Finset.mem_Ioc.mp hn
    apply Finset.mem_Icc.mpr
    dsimp [g]
    exact ⟨by omega, by omega⟩
  have hbase : ∀ n : ℕ, (b : ℝ) ^ ω n ≤ (1 + (b : ℝ)) ^ ω n := by
    intro n
    apply pow_le_pow_left₀ (Nat.cast_nonneg b)
    linarith
  calc
    _ = ∑ t ∈ A.image g, (b : ℝ) ^ ω t := by
      rw [Finset.sum_image hinj]
    _ ≤ ∑ t ∈ Finset.Icc 1 (3 * X), (b : ℝ) ^ ω t := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro t ht hnot
      positivity
    _ ≤ ∑ t ∈ Finset.Icc 1 (3 * X), (1 + (b : ℝ)) ^ ω t :=
      Finset.sum_le_sum (fun t ht => hbase t)
    _ ≤ _ := sum_distinctFactorMoment_le b (3 * X)

/-- Uniform second moment of square sieve weights for any squarefree-product
support and bounded coefficients. -/
theorem sum_sieveWeight_sq_le {k X : ℕ} (hk : 0 < k) (hX : 1 ≤ X)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (hshift : ∀ i, h i ≤ X)
    (B : ℝ) (hB : 0 ≤ B)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i))
    (hcoeff : ∀ d ∈ D, |coeff d| ≤ B) :
    (∑ n ∈ Finset.Ioc X (2 * X), sieveWeight D coeff h n ^ 2) ≤
      B ^ 4 * ((k : ℝ) * (((3 * X : ℕ) : ℝ) *
        logScale (3 * X) ^ (2 ^ (4 * k)))) := by
  classical
  let A := Finset.Ioc X (2 * X)
  have hpoint (n : ℕ) (hn : n ∈ A) :
      sieveWeight D coeff h n ^ 2 ≤ B ^ 4 *
        ∑ i : Fin k, (((2 ^ (4 * k) : ℕ) : ℝ) ^ ω (n + h i)) := by
    apply sieveWeight_sq_le_factorMoments hk D coeff h n B hB _ hsq hcoeff
    intro i
    have hn' := Finset.mem_Ioc.mp hn
    omega
  calc
    _ ≤ ∑ n ∈ A, B ^ 4 *
        ∑ i : Fin k, (((2 ^ (4 * k) : ℕ) : ℝ) ^ ω (n + h i)) :=
      Finset.sum_le_sum hpoint
    _ = B ^ 4 * ∑ i : Fin k, ∑ n ∈ A,
        (((2 ^ (4 * k) : ℕ) : ℝ) ^ ω (n + h i)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ B ^ 4 * ∑ _i : Fin k, (((3 * X : ℕ) : ℝ) *
        logScale (3 * X) ^ (2 ^ (4 * k))) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB _)
      exact Finset.sum_le_sum (fun i hi => shifted_factorMoment_sum_le k X (h i) hX (hshift i))
    _ = _ := by simp

#print axioms contributingVectors_card_le
#print axioms sieveWeight_sq_le_factorMoments
#print axioms shifted_factorMoment_sum_le
#print axioms sum_sieveWeight_sq_le

end Maynard.QuantitativeWeight
