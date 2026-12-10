/-
Copyright (c) 2026 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arend Mellendijk (original divisor-interval inversion argument)
-/
import FormalConjecturesUtil

/-!
# Truncated Selberg weights

The weights are defined by summing over multiples in a truncated set of divisors. This
makes the inner sum in Mathlib's diagonalization of `BoundingSieve.mainSum` a dual Möbius
inversion. The divisor-interval inversion argument is adapted from Arend Mellendijk's
`moebius_inv_dvd_lower_bound` in `LeanPool/SelbergSieve4/AuxResults.lean`.
-/

namespace Erdos970.SelbergAux

noncomputable section

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Divisors of `P` up to and including `R`. -/
def truncDivs (P R : ℕ) : Finset ℕ := P.divisors.filter (· ≤ R)

/-- The truncated sum of Selberg terms. -/
def G (s : BoundingSieve) (R : ℕ) : ℝ :=
  ∑ t ∈ truncDivs s.prodPrimes R, s.selbergTerms t

/-- The Selberg weight at `d`, defined by summing over its truncated multiples. -/
def w (s : BoundingSieve) (R d : ℕ) : ℝ :=
  (μ d : ℝ) * (s.nu d)⁻¹ / G s R *
    ∑ t ∈ truncDivs s.prodPrimes R, if d ∣ t then s.selbergTerms t else 0

/-- For a cutoff of at least one, the positive summands of `G` include the term at one. -/
theorem G_pos (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) : 0 < G s R := by
  unfold G truncDivs
  apply Finset.sum_pos
  · intro t ht
    exact BoundingSieve.selbergTerms_pos (dvd_of_mem_divisors (mem_filter.mp ht).1)
  · exact ⟨1, mem_filter.mpr ⟨one_mem_divisors.mpr s.prodPrimes_squarefree.ne_zero, hR⟩⟩

/-- The weights are normalized at one. -/
theorem w_one (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) : w s R 1 = 1 := by
  simp only [w, moebius_apply_one, Int.cast_one, s.nu_mult.map_one, inv_one, one_mul,
    one_div, one_dvd, if_true]
  exact inv_mul_cancel₀ (G_pos s R hR).ne'

/-- Dual Möbius inversion on a divisor interval of a squarefree number. -/
theorem sum_moebius_interval {P t : ℕ} (hP : Squarefree P) (ht : t ∣ P) (l : ℕ) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ t then (μ d : ℝ) else 0) =
      if l = t then (μ l : ℝ) else 0 := by
  calc
    _ = ∑ d ∈ t.divisors, if l ∣ d then (μ d : ℝ) else 0 := by
      rw [← Nat.divisors_filter_dvd_of_dvd hP.ne_zero ht, Finset.sum_filter]
      simp_rw [← ite_and, and_comm]
    _ = _ := by
      refine (sum_eq_iff_sum_mul_moebius_eq_on
        (f := fun d ↦ if l ∣ d then (μ d : ℝ) else 0)
        (g := fun n ↦ if l = n then (μ l : ℝ) else 0)
        {n | Squarefree n} (fun _ _ ↦ Squarefree.squarefree_of_dvd)).mpr ?_ t
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero ht))
          (Squarefree.squarefree_of_dvd ht hP)
      intro n hn hnSq
      rw [sum_divisorsAntidiagonal' (fun a b ↦ (μ a : ℝ) * if l = b then (μ l : ℝ) else 0)]
      simp only [mul_ite_zero, sum_ite_eq, mem_divisors, and_iff_left hn.ne']
      split_ifs with hl
      · have hmul := Nat.div_mul_cancel hl
        have hc : (n / l).Coprime l := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hnSq)
        rw [← Int.cast_mul, ← isMultiplicative_moebius.map_mul_of_coprime hc, hmul]
      · rfl

/-- The inner sum in the diagonalization is supported on the truncated divisors. -/
theorem w_diagonal (s : BoundingSieve) (R l : ℕ) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w s R d else 0) =
      if l ∈ truncDivs s.prodPrimes R then (μ l : ℝ) * (s.selbergTerms l / G s R) else 0 := by
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors, ∑ t ∈ truncDivs s.prodPrimes R,
          (if l ∣ d ∧ d ∣ t then (μ d : ℝ) else 0) * (s.selbergTerms t / G s R) := by
      apply sum_congr rfl
      intro d hd
      by_cases hld : l ∣ d
      · have hν : s.nu d ≠ 0 := BoundingSieve.nu_ne_zero (dvd_of_mem_divisors hd)
        simp only [hld, if_true, true_and, w, Finset.mul_sum, mul_ite_zero, ite_zero_mul]
        apply sum_congr rfl
        intro t _
        split_ifs
        · rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc, mul_left_comm (s.nu d) (μ d : ℝ),
              mul_inv_cancel₀ hν, mul_one]
          ring
        · rfl
      · simp [hld]
    _ = ∑ t ∈ truncDivs s.prodPrimes R,
          (∑ d ∈ s.prodPrimes.divisors, if l ∣ d ∧ d ∣ t then (μ d : ℝ) else 0) *
            (s.selbergTerms t / G s R) := by
      rw [sum_comm]
      simp only [sum_mul]
    _ = ∑ t ∈ truncDivs s.prodPrimes R,
          if l = t then (μ l : ℝ) * (s.selbergTerms t / G s R) else 0 := by
      apply sum_congr rfl
      intro t ht
      rw [sum_moebius_interval s.prodPrimes_squarefree (dvd_of_mem_divisors (mem_filter.mp ht).1) l,
        ite_zero_mul]
    _ = _ := sum_ite_eq ..

/-- The main term of the truncated Selberg weights is exactly the reciprocal of `G`.
The identity also holds at cutoff zero, using the convention `0⁻¹ = 0` in `ℝ`. -/
theorem exact_main (s : BoundingSieve) (R : ℕ) :
    s.mainSum (BoundingSieve.lambdaSquared (w s R)) = (G s R)⁻¹ := by
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  calc
    _ = ∑ l ∈ s.prodPrimes.divisors, if l ≤ R then s.selbergTerms l / G s R ^ 2 else 0 := by
      apply sum_congr rfl
      intro l hl
      rw [w_diagonal]
      simp only [truncDivs, mem_filter, hl, true_and]
      split_ifs
      · have hμ : (μ l : ℝ) ^ 2 = 1 := by
          exact_mod_cast moebius_sq_eq_one_of_squarefree
            (BoundingSieve.squarefree_of_mem_divisors_prodPrimes hl)
        rw [mul_pow, hμ, one_mul, div_pow, ← mul_div_assoc, sq (s.selbergTerms l),
          ← mul_assoc, inv_mul_mul_self]
      · norm_num
    _ = G s R / G s R ^ 2 := by
      rw [← sum_filter, ← sum_div]
      rfl
    _ = _ := by rw [sq, div_self_mul_self']

end

end Erdos970.SelbergAux

/-
# An average bound for the squarefree divisor sum divided by the totient
-/

namespace Erdos970.SelbergAux

noncomputable section

open Finset

/-- For squarefree `n`, expanding a product over its primes gives a sum over its divisors. -/
private theorem divisor_expansion {n : ℕ} (hn : Squarefree n) (f : ℕ → ℝ) :
    (∑ d ∈ n.divisors, ∏ p ∈ d.primeFactors, f p) = ∏ p ∈ n.primeFactors, (1 + f p) := by
  rw [Finset.prod_one_add, ← Nat.divisors_filter_squarefree_of_squarefree hn,
    Nat.sum_divisors_filter_squarefree hn.ne_zero, Nat.factors_eq]
  refine sum_congr rfl fun s hs ↦ ?_
  have hs' : s ⊆ n.primeFactors := mem_powerset.mp hs
  rw [s.prod_val, Function.id_def,
    Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hs' hp)]

private theorem prod_prime_cast {n : ℕ} (hn : Squarefree n) :
    ∏ p ∈ n.primeFactors, (p : ℝ) = n := by
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]

private def primeWeight (p : ℕ) : ℝ := (2 : ℝ) / (p - 1 : ℕ)

private def divisorWeight (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, primeWeight p

private theorem primeWeight_nonneg (p : ℕ) : 0 ≤ primeWeight p := by
  unfold primeWeight
  positivity

private theorem divisorWeight_nonneg (d : ℕ) : 0 ≤ divisorWeight d :=
  prod_nonneg fun p _ ↦ primeWeight_nonneg p

/-- The squarefree ratio has local factor `(p + 1) / (p - 1) = 1 + 2 / (p - 1)`. -/
private theorem sigmaPhi_expansion {t : ℕ} (ht : Squarefree t) :
    (Nat.totient t : ℝ)⁻¹ * (∑ d ∈ t.divisors, (d : ℝ)) =
      ∑ u ∈ t.divisors, divisorWeight u := by
  have hσ : (∑ d ∈ t.divisors, (d : ℝ)) = ∏ p ∈ t.primeFactors, (1 + (p : ℝ)) := by
    rw [← divisor_expansion ht]
    exact sum_congr rfl fun d hd ↦
      (prod_prime_cast (ht.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))).symm
  have hφ : (Nat.totient t : ℝ) = ∏ p ∈ t.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree ht,
      Nat.div_self (Nat.pos_of_ne_zero ht.ne_zero), one_mul, Nat.cast_prod]
  refine Eq.trans ?_ (divisor_expansion ht primeWeight).symm
  rw [hφ, hσ, ← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp1' : (1 : ℝ) < p := by exact_mod_cast hp1
  rw [primeWeight, Nat.cast_sub hp1.le, Nat.cast_one]
  field_simp [ne_of_gt (sub_pos.mpr hp1')]
  ring

/-- The truncated divisors divisible by `u` are among the positive multiples of `u` up to `R`. -/
private theorem count_mul_le (P R u : ℕ) :
    (((P.divisors.filter (· ≤ R)).filter (u ∣ ·)).card : ℝ) * u ≤ R := by
  have hsub : (P.divisors.filter (· ≤ R)).filter (u ∣ ·) ⊆ (Ioc 0 R).filter (u ∣ ·) := by
    intro t ht
    obtain ⟨ht, hut⟩ := mem_filter.mp ht
    obtain ⟨ht, htR⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors ht, htR⟩, hut⟩
  have hcard := card_le_card hsub
  rw [Nat.Ioc_filter_dvd_card_eq_div] at hcard
  exact_mod_cast (Nat.mul_le_mul_right u hcard).trans (Nat.div_mul_le_self R u)

private theorem sigmaPhi_le_weight_sum (P R : ℕ) (hP : Squarefree P) :
    (∑ t ∈ P.divisors.filter (· ≤ R), (Nat.totient t : ℝ)⁻¹ * ∑ d ∈ t.divisors, (d : ℝ)) ≤
      (∑ u ∈ P.divisors, divisorWeight u / u) * R := by
  calc
    _ = ∑ u ∈ P.divisors, ∑ t ∈ P.divisors.filter (· ≤ R),
          if u ∣ t then divisorWeight u else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun t ht ↦ ?_
      have htP := Nat.dvd_of_mem_divisors (mem_filter.mp ht).1
      rw [sigmaPhi_expansion (hP.squarefree_of_dvd htP), ← sum_filter,
        Nat.divisors_filter_dvd_of_dvd hP.ne_zero htP]
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun u hu ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hu' : (0 : ℝ) < u := by exact_mod_cast Nat.pos_of_mem_divisors hu
      calc
        _ ≤ ((R : ℝ) / u) * divisorWeight u :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀ hu').mpr (count_mul_le P R u))
            (divisorWeight_nonneg u)
        _ = _ := by ring

private theorem weight_sum_eq_prod (P : ℕ) (hP : Squarefree P) :
    (∑ u ∈ P.divisors, divisorWeight u / u) = ∏ p ∈ P.primeFactors, (1 + primeWeight p / p) := by
  rw [← divisor_expansion hP]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [prod_div_distrib, prod_prime_cast (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hu))]
  rfl

private theorem primeWeight_div_nonneg (p : ℕ) : 0 ≤ primeWeight p / p :=
  div_nonneg (primeWeight_nonneg p) (Nat.cast_nonneg p)

/-- Extending the prime sum to all integers from `2` gives a telescoping upper bound. -/
private theorem sum_primeWeight_div_le (P : ℕ) :
    (∑ p ∈ P.primeFactors, primeWeight p / p) ≤ 2 := by
  have hsub : P.primeFactors ⊆ Ico 2 (P + 2) := fun p hp ↦
    mem_Ico.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
      lt_of_le_of_lt (Nat.le_of_mem_primeFactors hp) (by omega)⟩
  calc
    _ ≤ ∑ j ∈ Ico 2 (P + 2), primeWeight j / j :=
      sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ primeWeight_div_nonneg j
    _ = ∑ j ∈ Ico 2 (P + 2), (-primeWeight (j + 1) - -primeWeight j) := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 < j := (mem_Ico.mp hj).1
      have hj1' : (1 : ℝ) < j := by exact_mod_cast hj1
      simp only [primeWeight, Nat.add_sub_cancel, Nat.cast_sub hj1.le, Nat.cast_one]
      field_simp [ne_of_gt (sub_pos.mpr hj1'), ne_of_gt (zero_lt_one.trans hj1')]
      ring
    _ = -primeWeight (P + 2) - -primeWeight 2 :=
      sum_Ico_sub (fun j ↦ -primeWeight j) (by omega)
    _ ≤ 2 := by
      have h2 : primeWeight 2 = 2 := by norm_num [primeWeight]
      linarith [primeWeight_nonneg (P + 2)]

/-- The sum of `σ(t)/φ(t)` over divisors of a squarefree `P` up to `R` is at most `e² R`. -/
theorem sigmaPhi_sum_le (P R : ℕ) (hP : Squarefree P) :
    (∑ t ∈ P.divisors.filter (· ≤ R), (Nat.totient t : ℝ)⁻¹ * ∑ d ∈ t.divisors, (d : ℝ)) ≤
      Real.exp 2 * R := by
  refine (sigmaPhi_le_weight_sum P R hP).trans ?_
  rw [weight_sum_eq_prod P hP]
  exact mul_le_mul_of_nonneg_right
    ((Real.prod_one_add_le_exp_sum P.primeFactors primeWeight_div_nonneg).trans
      (Real.exp_le_exp.mpr (sum_primeWeight_div_le P))) (Nat.cast_nonneg R)

end

end Erdos970.SelbergAux

/-
# A harmonic lower bound for a truncated reciprocal-totient sum

Group the positive integers up to `R` by their radical. For each radical, cover the
corresponding integers by the products of prime powers with exponents from `1` to `R`.
This finite geometric-sum argument follows the idea of Arend Mellendijk's
`boundingSum_ge_sum` in `LeanPool/SelbergSieve4/Applications/PrimeCountingUpperBound.lean`.
-/

namespace Erdos970.SelbergAux

open Finset
open UniqueFactorizationMonoid (radical)

private theorem prime_geom_le (R : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑ e ∈ Icc 1 R, (p : ℝ)⁻¹ ^ e) ≤ ((p - 1 : ℕ) : ℝ)⁻¹ := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  calc
    _ ≤ (p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹) := by
      simpa only [← Ico_succ_right_eq_Icc, pow_one] using
        (geom_sum_Ico_le_of_lt_one (m := 1) (n := Order.succ R) (inv_nonneg.mpr (Nat.cast_nonneg p))
          (inv_lt_one_of_one_lt₀ hp'))
    _ = _ := by
      rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      field_simp

/-- Integers with radical `t` contribute at most the product of the local geometric sums,
which in turn is at most `1 / φ(t)`. -/
private theorem radical_fiber_le (R t : ℕ) (ht : Squarefree t) :
    (∑ j ∈ (Icc 1 R).filter (fun j ↦ radical j = t), (j : ℝ)⁻¹) ≤ (Nat.totient t : ℝ)⁻¹ := by
  classical
  let B := t.primeFactors.pi fun _ ↦ Icc 1 R
  let eval (v : (p : ℕ) → p ∈ t.primeFactors → ℕ) : ℕ :=
    ∏ p ∈ t.primeFactors.attach, (p : ℕ) ^ v p p.property
  have hcover : (Icc 1 R).filter (fun j ↦ radical j = t) ⊆ B.image eval := by
    intro j hj
    obtain ⟨hj, heq⟩ := mem_filter.mp hj
    obtain ⟨hjpos, hjR⟩ := mem_Icc.mp hj
    have hj0 : j ≠ 0 := by omega
    have hpr : t.primeFactors = j.primeFactors := by rw [← heq, Nat.primeFactors_radical]
    refine mem_image.mpr ⟨fun p _ ↦ j.factorization p, ?_, ?_⟩
    · apply mem_pi.mpr
      intro p hp
      obtain ⟨hpp, hpj⟩ := (Nat.mem_primeFactors_of_ne_zero hj0).mp (hpr ▸ hp)
      exact mem_Icc.mpr ⟨hpp.factorization_pos_of_dvd hj0 hpj, (Nat.factorization_lt p hj0).le.trans hjR⟩
    · change (∏ p ∈ t.primeFactors.attach, (p : ℕ) ^ j.factorization p) = j
      rw [prod_attach (f := fun p ↦ p ^ j.factorization p), hpr]
      exact (Nat.prod_primeFactors_pow_factorization hj0).symm
  calc
    _ ≤ ∑ j ∈ B.image eval, (j : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity
    _ ≤ ∑ v ∈ B, (eval v : ℝ)⁻¹ := sum_image_le_of_nonneg (f := fun j : ℕ ↦ (j : ℝ)⁻¹)
      fun _ _ ↦ by positivity
    _ = ∏ p ∈ t.primeFactors, ∑ e ∈ Icc 1 R, (p : ℝ)⁻¹ ^ e := by
      rw [prod_sum]
      apply sum_congr rfl
      intro v _
      simp only [eval, Nat.cast_prod, Nat.cast_pow, inv_pow, prod_inv_distrib]
    _ ≤ ∏ p ∈ t.primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹ :=
      prod_le_prod (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)
        (fun _ hp ↦ prime_geom_le R (Nat.prime_of_mem_primeFactors hp))
    _ = _ := by
      rw [prod_inv_distrib, Nat.totient_eq_div_primeFactors_mul,
        Nat.prod_primeFactors_of_squarefree ht, Nat.div_self (Nat.pos_of_ne_zero ht.ne_zero),
        one_mul, Nat.cast_prod]

/-- If `P` is squarefree and divisible by every prime up to `R`, the reciprocal totients
of its divisors up to `R` sum to at least `log (R + 1)`. -/
theorem totHarm (P R : ℕ) (hP : Squarefree P)
    (hfull : ∀ p : ℕ, p.Prime → p ≤ R → p ∣ P) :
    Real.log (R + 1 : ℕ) ≤ ∑ t ∈ P.divisors.filter (· ≤ R), (Nat.totient t : ℝ)⁻¹ := by
  have hmap : ∀ j ∈ Icc 1 R, radical j ∈ P.divisors.filter (· ≤ R) := by
    intro j hj
    obtain ⟨hjpos, hjR⟩ := mem_Icc.mp hj
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.radical_dvd_iff hP.ne_zero).mpr ?_, hP.ne_zero⟩,
      (Nat.radical_le_self_iff.mpr (by omega)).trans hjR⟩
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact (Nat.mem_primeFactors_of_ne_zero hP.ne_zero).mpr
      ⟨hprime, hfull p hprime ((Nat.le_of_mem_primeFactors hp).trans hjR)⟩
  refine (log_add_one_le_harmonic R).trans ?_
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [← sum_fiberwise_of_maps_to hmap]
  exact sum_le_sum fun t ht ↦ radical_fiber_le R t
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp ht).1))

end Erdos970.SelbergAux

/- # Selberg's upper sieve for a complete set of small primes in an interval
This version keeps the squared ℓ¹ norm of the Selberg weights in the remainder;
for interval discrepancies ≤1 this allows taking `R` exactly at the square root.
-/

section SelbergRows

open Nat Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Erdos970.SelbergAux
noncomputable section

private theorem mass_lambda (P : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, BoundingSieve.lambdaSquared f d) =
      (∑ d ∈ P.divisors, f d) ^ 2 := by
  classical
  by_cases hP : P = 0
  · simp [hP]
  unfold BoundingSieve.lambdaSquared
  calc
    _ = ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = a.lcm b then f a * f b else 0 := by
      apply sum_congr rfl
      intro d hd
      rw [← Nat.divisors_filter_dvd_of_dvd hP (dvd_of_mem_divisors hd)]
      simp_rw [sum_filter, ite_sum_zero, ← ite_and]
      apply sum_congr rfl; intro a ha
      apply sum_congr rfl; intro b hb
      by_cases h : d = a.lcm b
      · simp [h, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
      · simp [h]
    _ = _ := by
      rw [sq, sum_mul, sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [mul_sum, sum_comm]
      apply sum_congr rfl
      intro b hb
      rw [sum_ite_eq_of_mem']
      exact Nat.mem_divisors.mpr ⟨Nat.lcm_dvd_iff.mpr
        ⟨dvd_of_mem_divisors ha, dvd_of_mem_divisors hb⟩, hP⟩

theorem err_le_mass_sq (s : BoundingSieve) (f : ℕ → ℝ) (C : ℝ)
    (_hC : 0 ≤ C) (hr : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ C) :
    s.errSum (BoundingSieve.lambdaSquared f) ≤ C * (∑ d ∈ s.prodPrimes.divisors, |f d|)^2 := by
  rw [← mass_lambda]
  rw [BoundingSieve.errSum, Finset.mul_sum]
  apply sum_le_sum
  intro d hd
  rw [mul_comm C]
  apply mul_le_mul _ (hr d hd) (abs_nonneg _)
  · unfold BoundingSieve.lambdaSquared
    refine sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ ?_
    split_ifs <;> positivity
  · unfold BoundingSieve.lambdaSquared
    calc
      _ ≤ ∑ a ∈ d.divisors, |∑ b ∈ d.divisors, if d = a.lcm b then f a * f b else 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply sum_le_sum
        intro a ha
        convert Finset.abs_sum_le_sum_abs (fun b ↦ if d = a.lcm b then f a*f b else 0) d.divisors using 1
        simp [apply_ite abs, abs_mul]

private theorem term_eq_tot (s : BoundingSieve) (hν : ∀ d, s.nu d = (d : ℝ)⁻¹)
    {t : ℕ} (ht : t ∣ s.prodPrimes) : s.selbergTerms t = (t.totient : ℝ)⁻¹ := by
  have ht' := s.prodPrimes_squarefree.squarefree_of_dvd ht
  have hφ : (t.totient : ℝ) = ∏ p ∈ t.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree ht',
      Nat.div_self (Nat.pos_of_ne_zero ht'.ne_zero), one_mul, Nat.cast_prod]
  rw [BoundingSieve.selbergTerms_apply, hν, hφ, ← Finset.prod_inv_distrib]
  have hprod : (t : ℝ)⁻¹ = ∏ p ∈ t.primeFactors, (p : ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree ht']
  rw [hprod, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp1' : (1 : ℝ) < p := by exact_mod_cast hp1
  rw [hν, Nat.cast_sub hp1.le, Nat.cast_one]
  field_simp [ne_of_gt (sub_pos.mpr hp1'), ne_of_gt (zero_lt_one.trans hp1')]

/-- Exact harmonic denominator when the density is `1/d`. -/
theorem G_eq_tot (s : BoundingSieve) (hν : ∀ d, s.nu d = (d : ℝ)⁻¹) (R : ℕ) :
    G s R = ∑ t ∈ s.prodPrimes.divisors.filter (· ≤ R), (t.totient : ℝ)⁻¹ := by
  exact sum_congr rfl fun t ht ↦ term_eq_tot s hν (dvd_of_mem_divisors (mem_filter.mp ht).1)

/-- The ℓ¹ norm of the Möbius upper weights is only `O(R/G)`. -/
theorem w_l1 (s : BoundingSieve) (hν : ∀ d, s.nu d = (d : ℝ)⁻¹) (R : ℕ) (hR : 1 ≤ R) :
    ∑ d ∈ s.prodPrimes.divisors, |w s R d| ≤ Real.exp 2 * R / G s R := by
  have hG := G_pos s R hR
  rw [le_div_iff₀ hG, Finset.sum_mul]
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors, ∑ t ∈ truncDivs s.prodPrimes R,
        if d ∣ t then (t.totient : ℝ)⁻¹ * d else 0 := by
      apply sum_congr rfl
      intro d hd
      rw [w, hν, inv_inv, abs_mul, abs_div, abs_mul, abs_of_pos hG, Nat.abs_cast,
        ← Int.cast_abs, abs_moebius_eq_one_of_squarefree (s.squarefree_of_mem_divisors_prodPrimes hd),
        Int.cast_one, one_mul, abs_of_nonneg (a := ∑ t ∈ _, if d ∣ t then _ else 0)]
      · field_simp
        rw [mul_sum]
        apply sum_congr rfl
        intro t ht
        rw [term_eq_tot s hν (dvd_of_mem_divisors (mem_filter.mp ht).1), mul_comm]
        split_ifs <;> ring
      · apply sum_nonneg
        intro t ht
        split_ifs with h
        · exact (BoundingSieve.selbergTerms_pos (s := s)
            (dvd_of_mem_divisors (mem_filter.mp ht).1)).le
        · rfl
    _ = ∑ t ∈ s.prodPrimes.divisors.filter (· ≤ R), (t.totient : ℝ)⁻¹ *
          ∑ d ∈ t.divisors, (d : ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t ht
      rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero
        (dvd_of_mem_divisors (mem_filter.mp ht).1), mul_sum]
    _ ≤ _ := sigmaPhi_sum_le _ _ s.prodPrimes_squarefree

/-- Uniform Selberg upper estimate for a completely multiplicative weight of density `1/d`. -/
theorem selberg_upper (s : BoundingSieve) (hν : ∀ d, s.nu d = (d : ℝ)⁻¹)
    (R : ℕ) (hR : 1 ≤ R) (hC : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ 1) :
    s.siftedSum ≤ s.totalMass / G s R + (Real.exp 2 * R / G s R)^2 := by
  have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius _
    (BoundingSieve.upperMoebius_lambdaSquared _ (w_one s R hR))
  rw [exact_main, ← div_eq_mul_inv] at h
  refine h.trans (add_le_add le_rfl ?_)
  have h' := err_le_mass_sq s (w s R) 1 zero_le_one hC
  rw [one_mul] at h'
  exact h'.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun d _ ↦ abs_nonneg _) (w_l1 s hν R hR) _)

end
end Erdos970.SelbergAux

end SelbergRows

/- # Quantitative upper estimates for rough numbers in intervals -/
namespace Erdos970.SelbergAux
open Finset Nat
noncomputable section

private def intervalS (P : ℕ) (hP : Squarefree P) (a M : ℕ) : BoundingSieve where
  support := Ioc a (a + M)
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun _ ↦ 1
  weights_nonneg := by simp
  totalMass := M
  nu := ⟨fun d ↦ (d : ℝ)⁻¹, by simp⟩
  nu_mult := ⟨by simp, fun _ ↦ by simp [mul_comm]⟩
  nu_pos_of_prime := fun p hp _ ↦ inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp _ ↦ inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

private theorem intervalS_rem (P : ℕ) (hP : Squarefree P) (a M d : ℕ) (hd : 0 < d) :
    |(intervalS P hP a M).rem d| ≤ 1 := by
  let n := ((Ioc a (a + M)).filter (d ∣ ·)).card
  have hdis : Disjoint ((Ioc 0 a).filter (d ∣ ·)) ((Ioc a (a + M)).filter (d ∣ ·)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have ha := (mem_Ioc.mp (mem_filter.mp hx).1).2
    have hb := (mem_Ioc.mp (mem_filter.mp hy).1).1
    omega
  have hcount : (a / d + n) = (a + M) / d := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div, ← Nat.Ioc_filter_dvd_card_eq_div (a+M),
      ← Ioc_union_Ioc_eq_Ioc (a:=0) (Nat.zero_le a) (Nat.le_add_right a M),
      Finset.filter_union, Finset.card_union_of_disjoint hdis]
  have hb : (d : ℝ) * (↑(a / d) + (n : ℝ)) + ↑((a+M) % d) = a + M := by
    exact_mod_cast (by rw [hcount, Nat.div_add_mod] : d * (a / d + n) + (a+M)%d = a+M)
  have ha : (d : ℝ) * ↑(a / d) + ↑(a % d) = a := by exact_mod_cast Nat.div_add_mod a d
  have hmod1 : ((a+M)%d : ℕ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt (a+M) hd
  have hmod2 : (a%d : ℕ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt a hd
  have hr1 : (0 : ℝ) ≤ (a%d : ℕ) := Nat.cast_nonneg _
  have hr2 : (0 : ℝ) ≤ ((a+M)%d : ℕ) := Nat.cast_nonneg _
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have heq : (intervalS P hP a M).rem d = (n * d - M) / (d : ℝ) := by
    simp only [intervalS, BoundingSieve.rem, BoundingSieve.multSum, ← sum_filter, sum_const,
      nsmul_one, n]
    change _ - _⁻¹ * (M : ℝ) = _
    field_simp
  rw [heq, abs_div, abs_of_pos hd', div_le_iff₀ hd', one_mul, abs_le]
  constructor <;> nlinarith

/-- A sharp elementary upper bound for any interval sifted to `R`. -/
theorem interval_upper (P R : ℕ) (hP : Squarefree P) (hR : 1 ≤ R)
    (hfull : ∀ p : ℕ, p.Prime → p ≤ R → p ∣ P) (a M : ℕ) :
    ((((Ioc a (a+M)).filter (P.Coprime ·)).card : ℕ) : ℝ) ≤
      M / Real.log (R+1 : ℕ) + (Real.exp 2 * R / Real.log (R+1 : ℕ))^2 := by
  let s := intervalS P hP a M
  have hν : ∀ d, s.nu d = (d : ℝ)⁻¹ := fun _ ↦ rfl
  have h : s.siftedSum ≤ _ := selberg_upper s hν R hR
    (fun d hd ↦ intervalS_rem _ _ _ _ d (Nat.pos_of_mem_divisors hd))
  have hs : s.siftedSum = ((Ioc a (a+M)).filter (P.Coprime ·)).card := by
    simp only [s, BoundingSieve.siftedSum, intervalS, ← sum_filter, sum_const, nsmul_one]
  have hlog : Real.log (R+1 : ℕ) ≤ G s R := by
    rw [G_eq_tot s hν]; exact totHarm _ _ hP hfull
  have hpos : 0 < Real.log (R+1 : ℕ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R+1))
  rw [hs] at h
  refine h.trans (add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg M) hpos hlog)
    (pow_le_pow_left₀ (a := _ / G s R) (div_nonneg (by positivity) (G_pos _ _ hR).le)
      (div_le_div_of_nonneg_left (by positivity) hpos hlog) _))

/-- Formulation for arbitrary omitted classes (CRT translates them to the zeros of `primorial R`). -/
theorem admissible_upper (V : Finset ℕ) (M R : ℕ) (hR : 1 ≤ R) (hV : V ⊆ range M)
    (havoid : ∀ p : ℕ, p.Prime → p ≤ R → ∃ r : ℕ, ∀ i ∈ V, ¬ i ≡ r [MOD p]) :
    (V.card : ℝ) ≤ M / Real.log (R+1 : ℕ) + (Real.exp 2 * R / Real.log (R+1 : ℕ))^2 := by
  classical
  have hr : ∀ p ∈ primesLE R, ∃ r : ℕ, ∀ i ∈ V, ¬ i ≡ r [MOD p] := by
    intro p hp; exact havoid p (prime_of_mem_primesLE hp) (le_of_mem_primesLE hp)
  choose r hr using hr
  let f := fun p ↦ if h : p ∈ primesLE R then r p h else 0
  have hpair : (↑(primesLE R) : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun _ hp _ hq hpq ↦ (Nat.coprime_primes (prime_of_mem_primesLE hp) (prime_of_mem_primesLE hq)).2 hpq
  obtain ⟨u, hu⟩ := Nat.chineseRemainderOfFinset f id (primesLE R)
    (fun p hp ↦ (prime_of_mem_primesLE hp).ne_zero) hpair
  let P := primorial R
  let U := u + P * M
  have hMU : M ≤ U := by
    have h := Nat.mul_le_mul_right M (primorial_pos R)
    dsimp [P,U]; omega
  have hsub : V.image (U - ·) ⊆ (Ioc (U-M) ((U-M)+M)).filter (P.Coprime ·) := by
    rintro _ hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have hiM := mem_range.mp (hV hi)
    refine Finset.mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    by_contra hn
    obtain ⟨p, hp, hpP, hpi⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hpr : p ≤ R := hp.dvd_primorial_iff.mp hpP
    have hp' : p ∈ primesLE R := mem_primesLE.mpr ⟨hpr,hp⟩
    have hiU : i ≡ U [MOD p] := (Nat.modEq_iff_dvd' (by omega)).2 hpi
    have huU : u ≡ U [MOD p] := (Nat.modEq_iff_dvd' (by dsimp [U]; omega)).2 (by
      simpa [U] using dvd_mul_of_dvd_left hpP M)
    apply hr p hp' i hi
    simpa [f, hp'] using hiU.trans (huU.symm.trans (hu p hp'))
  have hinj : Set.InjOn (U - ·) (V : Set ℕ) := by
    intro i hi j hj heq
    have hi' := mem_range.mp (hV hi)
    have hj' := mem_range.mp (hV hj)
    change U - i = U - j at heq
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hcard
  refine (Nat.cast_le (α := ℝ) |>.mpr hcard).trans <| interval_upper P R (squarefree_primorial R) hR
    (fun p hp hpR ↦ hp.dvd_primorial_iff.mpr hpR) (U-M) M

/-- At cutoff `√M` there is no logarithmic-logarithmic loss in the error term. -/
theorem admissible_upper_sqrt (V : Finset ℕ) (M : ℕ) (hM : 1 < M) (hV : V ⊆ range M)
    (havoid : ∀ p : ℕ, p.Prime → p ≤ M.sqrt → ∃ r : ℕ, ∀ i ∈ V, ¬ i ≡ r [MOD p]) :
    (V.card : ℝ) ≤ 2 * M / Real.log M + 4 * Real.exp 4 * M / (Real.log M)^2 := by
  have hR : 1 ≤ M.sqrt := Nat.sqrt_pos.mpr (by omega)
  have h := admissible_upper V M M.sqrt hR hV havoid
  have hM' : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hln : 0 < Real.log M := Real.log_pos (by exact_mod_cast hM)
  have hls : Real.log M / 2 ≤ Real.log (M.sqrt+1 : ℕ) := by
    have hsq : (M : ℝ) ≤ (↑(M.sqrt+1 : ℕ) : ℝ)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' M).le
    have hh := Real.log_le_log hM' hsq
    rw [Real.log_pow, Nat.cast_ofNat] at hh
    linarith
  have hs : (M.sqrt : ℝ)^2 ≤ M := by exact_mod_cast (Nat.sqrt_le' M)
  have he : Real.exp 2 ^ 2 = Real.exp 4 := by
    rw [sq, ← Real.exp_add]; norm_num
  refine h.trans (add_le_add ?_ ?_)
  · calc
      _ ≤ (M : ℝ) / (Real.log M / 2) := div_le_div_of_nonneg_left hM'.le (by positivity) hls
      _ = _ := by ring
  · calc
      _ ≤ (Real.exp 2 * M.sqrt / (Real.log M / 2)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (by positivity) (by positivity))
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hls) _
      _ = 4 * Real.exp 4 * (M.sqrt : ℝ)^2 / (Real.log M)^2 := by rw [← he]; ring
      _ ≤ _ := by gcongr

end
end Erdos970.SelbergAux

/- # Cardinality bounds for a residue class of a sifted set -/

section APBound

open Finset Nat

namespace Erdos970.Tail5

private theorem quotient_image_card (V : Finset ℕ) (p r : ℕ) :
    ((V.filter (fun i => i ≡ r [MOD p])).image (· / p)).card =
      (V.filter (fun i => i ≡ r [MOD p])).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj hij
  have hir : i % p = r % p := (mem_filter.mp hi).2
  have hjr : j % p = r % p := (mem_filter.mp hj).2
  calc
    i = p * (i / p) + i % p := (Nat.div_add_mod i p).symm
    _ = p * (j / p) + j % p := by rw [show i / p = j / p from hij, hir, hjr]
    _ = j := Nat.div_add_mod j p

private theorem quotient_image_subset (V : Finset ℕ) (X p r : ℕ) (hp : 0 < p)
    (hV : V ⊆ Icc 1 X) :
    (V.filter (fun i => i ≡ r [MOD p])).image (· / p) ⊆ range (X / p + 1) := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  have hiX := (mem_Icc.mp (hV (mem_filter.mp hi).1)).2
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div hiX le_rfl hp.ne'))

/-- A row modulo `p` in `[1,X]` has at most `X / p + 1` elements. -/
theorem row_card_le_div_add (V : Finset ℕ) (X p r : ℕ) (hp : 0 < p)
    (hV : V ⊆ Icc 1 X) :
    (V.filter (fun i => i ≡ r [MOD p])).card ≤ X / p + 1 := by
  simpa only [quotient_image_card, card_range] using
    Finset.card_le_card (quotient_image_subset V X p r hp hV)

/-- Lift an omitted class into the row by CRT; its quotient is omitted after compression. -/
private theorem quotient_image_omits (V : Finset ℕ) (p r q a : ℕ) (hpq : p.Coprime q)
    (ha : ∀ i ∈ V, ¬ i ≡ a [MOD q]) :
    ∃ b : ℕ, ∀ j ∈ (V.filter (fun i => i ≡ r [MOD p])).image (· / p), ¬ j ≡ b [MOD q] := by
  obtain ⟨u, hur, hua⟩ := Nat.chineseRemainder hpq r a
  refine ⟨u / p, ?_⟩
  intro j hj hju
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  obtain ⟨hiV, hir⟩ := mem_filter.mp hi
  have hrem : i % p = u % p := hir.trans hur.symm
  apply ha i hiV
  calc
    i = p * (i / p) + i % p := (Nat.div_add_mod i p).symm
    _ ≡ p * (u / p) + i % p [MOD q] := (hju.mul_left p).add_right _
    _ = u := by rw [hrem, Nat.div_add_mod]
    _ ≡ a [MOD q] := hua

/-- The sharp sieve bound for a single row of a set omitting classes below `√X`. -/
theorem row_upper (V : Finset ℕ) (X p r : ℕ) (hp : p.Prime) (hV : V ⊆ Icc 1 X)
    (hSmall : ∀ q : ℕ, q.Prime → (q : ℝ) < Real.sqrt X →
      ∃ a : ℕ, ∀ i ∈ V, ¬ i ≡ a [MOD q])
    (hpBig : Real.sqrt X ≤ p) (hX : 16 ≤ X) (hM : 2 ≤ X / p + 1) :
    ((V.filter (fun i => i ≡ r [MOD p])).card : ℝ) ≤
      2 * (X / p + 1 : ℕ) / Real.log (X / p + 1 : ℕ) +
      4 * Real.exp 4 * (X / p + 1 : ℕ) / (Real.log (X / p + 1 : ℕ))^2 := by
  rw [← quotient_image_card V p r]
  apply Erdos970.SelbergAux.admissible_upper_sqrt _ _ hM (quotient_image_subset V X p r hp.pos hV)
  intro q hq hcut
  have hMX : X / p + 1 < X := by
    have : X / p ≤ X / 2 := Nat.div_le_div_left hp.two_le (by decide)
    omega
  have hqX : (q : ℝ) < Real.sqrt X := (Real.lt_sqrt (Nat.cast_nonneg q)).mpr (by
    exact_mod_cast (Nat.le_sqrt'.mp hcut).trans_lt hMX)
  have hqp : q < p := by exact_mod_cast hqX.trans_le hpBig
  obtain ⟨a, ha⟩ := hSmall q hq hqX
  exact quotient_image_omits V p r q a ((Nat.coprime_primes hp hq).mpr hqp.ne') ha

end Erdos970.Tail5

end APBound

/- # Reciprocal mass of primes between `√X` and `√X (log X)²` -/

namespace Erdos970.Tail5

open Finset Filter

/-- Chebyshev's theta bound controls one dyadic interval, uniformly in its left endpoint. -/
private theorem prime_mass_dyad {a Y : ℝ} (ha : 1 < a) (haY : a ≤ Y)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y ≤ p ∧ (p : ℝ) ≤ 2 * Y) :
    ∑ p ∈ P, (p : ℝ)⁻¹ ≤ 2 * Real.log 4 / Real.log a := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hY0 : 0 < Y := ha0.trans_le haY
  have hlog : 0 < Real.log a := Real.log_pos ha
  have htheta : ∑ p ∈ P, Real.log p ≤ Real.log 4 * (2 * Y) := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (by positivity : 0 ≤ 2 * Y))
    rw [Chebyshev.theta_eq_sum_primesLE]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hP p hp).2.2, (hP p hp).1⟩
    · exact fun p _ _ ↦ Real.log_natCast_nonneg p
  calc
    _ ≤ ∑ p ∈ P, Real.log p / (Y * Real.log a) := by
      apply sum_le_sum
      intro p hp
      have hYp := (hP p hp).2.1
      have hp0 := hY0.trans_le hYp
      rw [← one_div, div_le_div_iff₀ hp0 (mul_pos hY0 hlog), one_mul, mul_comm (Real.log p)]
      exact mul_le_mul hYp (Real.log_le_log ha0 (haY.trans hYp)) hlog.le hp0.le
    _ = (∑ p ∈ P, Real.log p) / (Y * Real.log a) := by rw [sum_div]
    _ ≤ Real.log 4 * (2 * Y) / (Y * Real.log a) := by gcongr
    _ = _ := by field_simp

/-- The half-open interval `[a, a * 2^k)` costs at most `k` dyadic bounds. -/
private theorem prime_mass_dyads {a : ℝ} (ha : 1 < a) (k : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ a ≤ p ∧ (p : ℝ) < a * 2 ^ k) :
    ∑ p ∈ P, (p : ℝ)⁻¹ ≤ (k : ℝ) * (2 * Real.log 4 / Real.log a) := by
  classical
  induction k generalizing P with
  | zero =>
    have hempty : P = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      obtain ⟨_, hlo, hhi⟩ := hP p hp
      simp only [pow_zero, mul_one] at hhi
      exact hlo.not_gt hhi
    simp [hempty]
  | succ k ih =>
    let low := fun p : ℕ ↦ (p : ℝ) < a * 2 ^ k
    rw [← sum_filter_add_sum_filter_not P low, Nat.cast_succ, add_mul, one_mul]
    apply add_le_add
    · apply ih
      intro p hp
      obtain ⟨hp, hlo⟩ := mem_filter.mp hp
      exact ⟨(hP p hp).1, (hP p hp).2.1, hlo⟩
    · apply prime_mass_dyad (Y := a * 2 ^ k) ha
      · exact le_mul_of_one_le_right (zero_lt_one.trans ha).le (one_le_pow₀ (by norm_num))
      · intro p hp
        obtain ⟨hp, hhi⟩ := mem_filter.mp hp
        refine ⟨(hP p hp).1, le_of_not_gt hhi, ?_⟩
        simpa only [pow_succ, mul_left_comm, mul_assoc, mul_comm] using (hP p hp).2.2.le

/-- The reciprocal mass of any prime subset of `[√X, √X (log X)²]` is eventually
at most an absolute constant times `log log X / log X`. -/
theorem prime_tail_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Real.sqrt X ≤ p ∧ p ≤ Real.sqrt X * (Real.log X) ^ 2) →
      ∑ p ∈ P, (p : ℝ)⁻¹ ≤ C * Real.log (Real.log X) / Real.log X := by
  refine ⟨24, by norm_num, ?_⟩
  have hlogNat : Tendsto (fun X : ℕ ↦ Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp hlogNat).eventually_ge_atTop (Real.log 2),
    eventually_gt_atTop (1 : ℕ)] with X hll hX
  change Real.log 2 ≤ Real.log (Real.log X) at hll
  have hx : 1 < (X : ℝ) := by exact_mod_cast hX
  have hs : 1 < Real.sqrt X := Real.lt_sqrt_of_sq_lt (by simpa using hx)
  have hlogX := Real.log_pos hx
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let t := 2 * Real.log (Real.log X) / Real.log 2
  let k := ⌊t⌋₊ + 1
  have hspan : (Real.log X) ^ 2 < (2 : ℝ) ^ k := by
    apply Real.lt_pow_of_log_lt (by norm_num)
    rw [Real.log_pow]
    apply (div_lt_iff₀ h2).mp
    simpa [k, t] using Nat.lt_floor_add_one t
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (by norm_num) (h2.le.trans hll)) h2.le
  have hfloor : (⌊t⌋₊ : ℝ) * Real.log 2 ≤ 2 * Real.log (Real.log X) :=
    (le_div_iff₀ h2).mp (Nat.floor_le ht)
  have hk : (k : ℝ) * Real.log 2 ≤ 3 * Real.log (Real.log X) := by
    simp only [k, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [hfloor, hll]
  intro P hP
  calc
    _ ≤ (k : ℝ) * (2 * Real.log 4 / Real.log (Real.sqrt X)) := by
      apply prime_mass_dyads hs
      intro p hp
      obtain ⟨hprime, hlo, hhi⟩ := hP p hp
      exact ⟨hprime, hlo, hhi.trans_lt (mul_lt_mul_of_pos_left hspan (zero_lt_one.trans hs))⟩
    _ = (8 * ((k : ℝ) * Real.log 2)) / Real.log X := by
      rw [Real.log_sqrt (Nat.cast_nonneg X), Real.log_four_eq]
      field_simp
      norm_num
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hk]) hlogX.le

end Erdos970.Tail5

/- # The cost of primes at and above the square-root cutoff in a full cover. -/

namespace Erdos970.Tail5
open Filter Finset Nat
open scoped BigOperators Topology

private theorem eventually_size : ∀ᶠ X : ℕ in atTop, 16 ≤ X ∧
    (4 : ℝ) ≤ Real.log X ∧ 1 ≤ Real.log (Real.log X) ∧
    (Real.log X)^2 ≤ Real.sqrt (Real.sqrt X) := by
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1/4 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have h1' := tendsto_natCast_atTop_atTop.eventually h1
  filter_upwards [eventually_ge_atTop 16, hl.eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp hl).eventually_ge_atTop 1, h1'] with X hX hL hLL hT
  change 4 ≤ Real.log (X : ℝ) at hL
  refine ⟨hX,hL,hLL,?_⟩
  have hx : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hconv : (X : ℝ)^(1/4 : ℝ) = Real.sqrt (Real.sqrt X) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
    norm_num
  simp only [Real.norm_eq_abs, one_mul, hconv, Real.rpow_ofNat] at hT
  simpa only [abs_of_nonneg (sq_nonneg (Real.log (X:ℝ))), abs_of_nonneg (Real.sqrt_nonneg _)] using hT

private theorem mid_row (X p r : ℕ) (V : Finset ℕ) (hX : 16 ≤ X) (hL : 4 ≤ Real.log X)
    (hT : (Real.log X)^2 ≤ Real.sqrt (Real.sqrt X)) (hV : V ⊆ Icc 1 X)
    (hSmall : ∀ q : ℕ, q.Prime → (q : ℝ) < Real.sqrt X → ∃ a : ℕ, ∀ i ∈ V, ¬ i ≡ a [MOD q])
    (hp : p.Prime) (hlo : Real.sqrt X ≤ p) (hhi : p ≤ Real.sqrt X * (Real.log X)^2) :
    ((V.filter (fun i ↦ i ≡ r [MOD p])).card : ℝ) ≤
      (8 * (2+4*Real.exp 4) * X / Real.log X) * (p : ℝ)⁻¹ := by
  let m := X / p + 1
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hH2 := Real.sq_sqrt (Nat.cast_nonneg X : (0:ℝ) ≤ X)
  have hH := Real.sqrt_nonneg (X : ℝ)
  have hw := Real.sqrt_nonneg (Real.sqrt X)
  have hW2 := Real.sq_sqrt hH
  have hw1 : 1 < Real.sqrt (Real.sqrt X) := by
    apply Real.lt_sqrt_of_sq_lt; apply Real.lt_sqrt_of_sq_lt; norm_num; exact_mod_cast (by omega : 1 < X)
  have hratio : Real.sqrt (Real.sqrt X) ≤ (X:ℝ)/p := by
    apply (le_div_iff₀ hp').2
    calc
      _ ≤ Real.sqrt (Real.sqrt X) * (Real.sqrt X * Real.sqrt (Real.sqrt X)) := by gcongr; exact hhi.trans (by gcongr)
      _ = _ := by nlinarith only [hW2, hH2, congr_arg (· * Real.sqrt X) hW2]
  have hmf : (X:ℝ)/p < m := by
    apply (div_lt_iff₀ hp').2
    simpa [m, mul_comm] using (by exact_mod_cast Nat.lt_mul_div_succ X hp.pos : (X:ℝ) < (p:ℝ) * ((X/p+1:ℕ):ℝ))
  have hm' : 2 ≤ m := by
    have h : (1:ℝ) < m := hw1.trans (hratio.trans_lt hmf)
    exact_mod_cast h
  have hmlog : Real.log X / 4 ≤ Real.log m := by
    have := Real.log_le_log (zero_lt_one.trans hw1) (hratio.trans hmf.le)
    rw [Real.log_sqrt hH, Real.log_sqrt (Nat.cast_nonneg X)] at this
    linarith
  have hmlog1 : 1 ≤ Real.log m := by linarith
  have hm_le : (m:ℝ) ≤ 2*((X:ℝ)/p) := by
    dsimp [m]; push_cast; linarith [(Nat.cast_div_le : ((X/p:ℕ):ℝ) ≤ (X:ℝ)/p), hw1.trans_le hratio]
  have hu := row_upper V X p r hp hV hSmall hlo hX hm'
  change _ ≤ 2 * (m : ℝ) / _ + 4 * _ * (m:ℝ) / _ at hu
  have hml : 0 < Real.log m := zero_lt_one.trans_le hmlog1
  have hL' : 0 < Real.log X := by linarith
  refine hu.trans ?_
  calc
    _ ≤ (2+4*Real.exp 4) * m / Real.log m := by
      rw [add_mul, add_div]; gcongr; nlinarith [mul_nonneg hml.le (sub_nonneg.mpr hmlog1)]
    _ ≤ (2+4*Real.exp 4) * (2*((X:ℝ)/p)) / (Real.log X / 4) := by
      apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hmlog
    _ = _ := by ring

/-- In a cover by at most `C₀ √X` rows, a subset omitting one class at each small prime and
covered by its large rows has cardinality `O(X log log X / log² X)`, uniformly in all labels. -/
theorem upper_tail (C₀ : ℝ) (hc : 0 < C₀) : ∃ C > (0:ℝ), ∀ᶠ X : ℕ in atTop,
    ∀ (V P : Finset ℕ) (r : ℕ → ℕ), V ⊆ Icc 1 X →
    (∀ q : ℕ, q.Prime → (q : ℝ) < Real.sqrt X → ∃ a : ℕ, ∀ i ∈ V, ¬ i ≡ a [MOD q]) →
    (P.card : ℝ) ≤ C₀ * Real.sqrt X → (∀ p ∈ P, p.Prime) →
    (∀ i ∈ V, ∃ p ∈ P, Real.sqrt X ≤ p ∧ i ≡ r p [MOD p]) →
    (V.card : ℝ) ≤ C * X * Real.log (Real.log X) / (Real.log X)^2 := by
  obtain ⟨C₁,hc₁,hm⟩ := prime_tail_mass
  let c := 8 * (2+4*Real.exp 4)
  have hcp : 0 < c := by dsimp [c]; positivity
  refine ⟨c*C₁+2*C₀, by positivity, ?_⟩
  filter_upwards [eventually_size,hm] with X hX hmass
  intro V P r hV hs hP hprime hcov
  obtain ⟨h16,hL4,hLL,hT⟩ := hX
  let H := Real.sqrt X
  let L := Real.log X
  let Q := P.filter (fun p : ℕ ↦ H ≤ (p:ℝ) ∧ p ≤ H * L^2)
  let D := P.filter (fun p : ℕ ↦ H * L^2 < p)
  let row := fun p ↦ V.filter (fun i ↦ i ≡ r p [MOD p])
  have hx : (0:ℝ) < X := by exact_mod_cast (by omega : 0<X)
  have hH : 0 < H := Real.sqrt_pos.mpr hx
  have hL : 0 < L := by change 0 < Real.log X; linarith
  have hH1 : 1 ≤ H := by apply (Real.le_sqrt (by norm_num) hx.le).2; norm_num; exact_mod_cast (by omega : 1≤X)
  have hshape : L^2 ≤ H := hT.trans (Real.sqrt_le_iff.mpr ⟨hH.le, by nlinarith [sq_nonneg (H-1)]⟩)
  have hsq : H^2 = X := Real.sq_sqrt hx.le
  have hqm := hmass Q (by
    intro p hp; obtain ⟨hpP,h1,h2⟩ := Finset.mem_filter.mp hp; exact ⟨hprime p hpP,h1,h2⟩)
  have hmidsum : (∑ p ∈ Q, ((row p).card : ℝ)) ≤ c * X / L * (C₁*Real.log L / L) := by
    calc
      _ ≤ ∑ p ∈ Q, (c * X / L) * (p:ℝ)⁻¹ := by
        apply sum_le_sum; intro p hp; obtain ⟨hpP,h1,h2⟩ := mem_filter.mp hp
        exact mid_row X p (r p) V h16 hL4 hT hV hs (hprime p hpP) h1 h2
      _ = (c*X/L) * ∑ p ∈ Q, (p:ℝ)⁻¹ := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hqm (by positivity)
  have hlarge : (∑ p ∈ D, ((row p).card : ℝ)) ≤ 2*C₀*X/L^2 := by
    calc
      _ ≤ ∑ _p ∈ D, (H/L^2 + 1) := by
        apply sum_le_sum; intro p hp
        obtain ⟨hpP,hbig⟩ := mem_filter.mp hp
        have hp' := (hprime p hpP).pos
        have hc := row_card_le_div_add V X p (r p) hp' hV
        calc
          _ ≤ ((X/p+1 : ℕ):ℝ) := by exact_mod_cast hc
          _ ≤ (X:ℝ)/p+1 := by push_cast; exact add_le_add_left (Nat.cast_div_le (α:=ℝ)) _
          _ ≤ _ := by
            apply add_le_add_left _ _
            rw [div_le_div_iff₀ (by exact_mod_cast hp') (by positivity : 0<L^2)]
            calc
              _ = H * (H * L^2) := by rw [← hsq]; ring
              _ ≤ H * p := by gcongr
      _ = D.card * (H/L^2+1) := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ (C₀*H)*(H/L^2+H/L^2) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact ((Nat.cast_le (α:=ℝ)).mpr (card_filter_le ..)).trans hP
        · gcongr; exact (one_le_div (by positivity)).mpr hshape
      _ = _ := by rw [← hsq]; ring
  have hU : V ⊆ Q.biUnion row ∪ D.biUnion row := by
    intro i hi
    obtain ⟨p,hp,hH,hmod⟩ := hcov i hi
    by_cases hp' : (p:ℝ) ≤ H * L^2
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,hH,hp'⟩,mem_filter.mpr ⟨hi,hmod⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,lt_of_not_ge hp'⟩,mem_filter.mpr ⟨hi,hmod⟩⟩)
  have hVcard := (card_le_card hU).trans ((card_union_le ..).trans (Nat.add_le_add (card_biUnion_le ..) (card_biUnion_le ..)))
  calc
    _ ≤ (∑ p ∈ Q, ((row p).card : ℝ)) + ∑ p ∈ D, ((row p).card : ℝ) := by exact_mod_cast hVcard
    _ ≤ (c*X/L)*(C₁*Real.log L/L) + 2*C₀*X/L^2 := add_le_add hmidsum hlarge
    _ ≤ _ := by change _ ≤ (c*C₁+2*C₀)*(X:ℝ)*Real.log L/L^2; field_simp; nlinarith [mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg X)) (sub_nonneg.mpr hLL)]

end Erdos970.Tail5
