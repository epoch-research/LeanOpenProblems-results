import Submission.GPY.FullLocalDiagonal

/-!
# Finite two-variable Euler product for GPY local sums

For squarefree `W`, a double lcm-density sum over divisors of `W` factors
exactly into four local choices at each prime.  This is the finite algebraic
precursor of the two-variable Euler products in GPY, *Primes in Tuples I*,
(7.8) and (9.12).  No convergence, contour shift, zero-free region, or
asymptotic local evaluation is asserted here.
-/

open Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

set_option maxHeartbeats 2000000

namespace GPY.FiniteEuler

variable {K : Type*} [CommRing K]

/-- The prime factors of an lcm are the union of the prime factors. -/
theorem primeFactors_lcm {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    (Nat.lcm d e).primeFactors = d.primeFactors ∪ e.primeFactors := by
  rw [← Nat.support_factorization, Nat.factorization_lcm hd he,
    Finsupp.support_sup, Nat.support_factorization, Nat.support_factorization]

/-- A squarefree-divisor sum weighted by complementary prime factors. -/
theorem sum_divisors_complement (W : ℕ) (hW : Squarefree W) (a b : ℕ → K) :
    (∑ d ∈ W.divisors,
      (∏ p ∈ d.primeFactors, a p) * (∏ p ∈ W.primeFactors \ d.primeFactors, b p)) =
      ∏ p ∈ W.primeFactors, (a p + b p) := by
  classical
  rw [Finset.prod_add]
  have hreindex :
      (∑ d ∈ W.divisors,
        (∏ p ∈ d.primeFactors, a p) * (∏ p ∈ W.primeFactors \ d.primeFactors, b p)) =
      ∑ A ∈ W.primeFactors.powerset,
        (∏ p ∈ (∏ p ∈ A, p).primeFactors, a p) *
          (∏ p ∈ W.primeFactors \ (∏ p ∈ A, p).primeFactors, b p) := by
    rw [← Nat.divisors_filter_squarefree_of_squarefree hW,
      Nat.sum_divisors_filter_squarefree hW.ne_zero, Nat.factors_eq]
    simp only [List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val, Function.id_def]
  rw [hreindex]
  apply Finset.sum_congr rfl
  intro A hA
  have hsub : A ⊆ W.primeFactors := Finset.mem_powerset.mp hA
  have hp : ∀ p ∈ A, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
  rw [Nat.primeFactors_prod hp]

/-- A multiplicative product over prime factors. -/
noncomputable def pf (a : ℕ → K) (n : ℕ) : K :=
  ArithmeticFunction.prodPrimeFactors a n

theorem pf_of_ne_zero (a : ℕ → K) {n : ℕ} (hn : n ≠ 0) :
    pf a n = ∏ p ∈ n.primeFactors, a p := by
  exact ArithmeticFunction.prodPrimeFactors_apply hn

/-- Summing a prime-factor product over squarefree divisors gives the
finite Euler product. -/
theorem sum_pf_divisors (W : ℕ) (hW : Squarefree W) (a : ℕ → K) :
    (∑ d ∈ W.divisors, pf a d) = ∏ p ∈ W.primeFactors, (1 + a p) := by
  have h := (ArithmeticFunction.IsMultiplicative.prodPrimeFactors a)
    |>.prodPrimeFactors_one_add_of_squarefree hW
  calc
    _ = ∏ p ∈ W.primeFactors, (1 + pf a p) := h.symm
    _ = ∏ p ∈ W.primeFactors, (1 + a p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      simp [pf, ArithmeticFunction.prodPrimeFactors_apply hprime.ne_zero, hprime.primeFactors]

/-- Multiplicativity of the local lcm factor, without division by a local
value (so it remains valid for zero densities). -/
theorem pf_lcm (v : ℕ → K) {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    pf v (Nat.lcm d e) = pf v d *
      ∏ p ∈ e.primeFactors, (if p ∈ d.primeFactors then 1 else v p) := by
  classical
  rw [pf_of_ne_zero v (Nat.lcm_ne_zero hd he), primeFactors_lcm hd he,
    pf_of_ne_zero v hd]
  have hsplit : d.primeFactors ∪ e.primeFactors =
      d.primeFactors ∪ (e.primeFactors \ d.primeFactors) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hsplit, Finset.prod_union (Finset.disjoint_sdiff)]
  congr 1
  rw [Finset.sdiff_eq_filter, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p hp
  by_cases h : p ∈ d.primeFactors <;> simp [h]

/-- For a fixed first divisor, the second divisor sum is a finite Euler
product. -/
theorem sum_second_divisor (W d : ℕ) (hW : Squarefree W) (hd : d ∈ W.divisors)
    (a b v : ℕ → K) :
    (∑ e ∈ W.divisors, pf a d * pf b e * pf v (Nat.lcm d e)) =
      (pf a d * pf v d) *
        ∏ p ∈ W.primeFactors, (1 + b p * (if p ∈ d.primeFactors then 1 else v p)) := by
  classical
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  let f : ℕ → K := fun p => b p * (if p ∈ d.primeFactors then 1 else v p)
  have hterm (e : ℕ) (he : e ∈ W.divisors) :
      pf a d * pf b e * pf v (Nat.lcm d e) =
        (pf a d * pf v d) * pf f e := by
    have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors he).ne'
    rw [pf_lcm v hd0 he0, pf_of_ne_zero b he0, pf_of_ne_zero f he0,
      Finset.prod_mul_distrib]
    ring
  calc
    _ = ∑ e ∈ W.divisors, (pf a d * pf v d) * pf f e :=
      Finset.sum_congr rfl hterm
    _ = (pf a d * pf v d) * ∑ e ∈ W.divisors, pf f e := by rw [Finset.mul_sum]
    _ = _ := by rw [sum_pf_divisors W hW f]


/-- The outer summand separates into the prime factors inside the first
squarefree divisor and its complement. -/
theorem outer_factor (W d : ℕ) (hW : Squarefree W) (hd : d ∈ W.divisors)
    (a b v : ℕ → K) :
    (pf a d * pf v d) *
        (∏ p ∈ W.primeFactors, (1 + b p * (if p ∈ d.primeFactors then 1 else v p))) =
      (∏ p ∈ d.primeFactors, a p * v p * (1 + b p)) *
        (∏ p ∈ W.primeFactors \ d.primeFactors, (1 + b p * v p)) := by
  classical
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hsub : d.primeFactors ⊆ W.primeFactors :=
    Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hW.ne_zero
  let f : ℕ → K := fun p => 1 + b p * (if p ∈ d.primeFactors then 1 else v p)
  have hin : (∏ p ∈ d.primeFactors, f p) =
      ∏ p ∈ d.primeFactors, (1 + b p) := by
    apply Finset.prod_congr rfl
    intro p hp
    dsimp only [f]
    rw [if_pos hp, mul_one]
  have hout : (∏ p ∈ W.primeFactors \ d.primeFactors, f p) =
      ∏ p ∈ W.primeFactors \ d.primeFactors, (1 + b p * v p) := by
    apply Finset.prod_congr rfl
    intro p hp
    dsimp only [f]
    rw [if_neg (Finset.mem_sdiff.mp hp).2]
  have hsplit : (∏ p ∈ W.primeFactors, f p) =
      (∏ p ∈ d.primeFactors, (1 + b p)) *
        ∏ p ∈ W.primeFactors \ d.primeFactors, (1 + b p * v p) := by
    rw [← Finset.prod_sdiff hsub, hin, hout]
    ring
  rw [pf_of_ne_zero a hd0, pf_of_ne_zero v hd0, ← Finset.prod_mul_distrib]
  change (∏ p ∈ d.primeFactors, a p * v p) * (∏ p ∈ W.primeFactors, f p) = _
  rw [hsplit, ← mul_assoc, ← Finset.prod_mul_distrib]

/-- Exact four-choice Euler factorization of a double lcm sum.  At each
prime the choices are in neither divisor, in the first only, in the second
only, or in both. -/
theorem finite_double_euler (W : ℕ) (hW : Squarefree W) (a b v : ℕ → K) :
    (∑ d ∈ W.divisors, ∑ e ∈ W.divisors,
      pf a d * pf b e * pf v (Nat.lcm d e)) =
    ∏ p ∈ W.primeFactors,
      (1 + a p * v p + b p * v p + a p * b p * v p) := by
  classical
  calc
    _ = ∑ d ∈ W.divisors,
        (pf a d * pf v d) *
          ∏ p ∈ W.primeFactors, (1 + b p * (if p ∈ d.primeFactors then 1 else v p)) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact sum_second_divisor W d hW hd a b v
    _ = ∑ d ∈ W.divisors,
        (∏ p ∈ d.primeFactors, a p * v p * (1 + b p)) *
          (∏ p ∈ W.primeFactors \ d.primeFactors, (1 + b p * v p)) := by
      exact Finset.sum_congr rfl (fun d hd => outer_factor W d hW hd a b v)
    _ = ∏ p ∈ W.primeFactors, (a p * v p * (1 + b p) + (1 + b p * v p)) :=
      sum_divisors_complement W hW _ _
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      ring

/-- The GPY signed form of the local factor. -/
theorem finite_signed_euler (W : ℕ) (hW : Squarefree W) (x y v : ℕ → K) :
    (∑ d ∈ W.divisors, ∑ e ∈ W.divisors,
      pf (fun p => -x p) d * pf (fun p => -y p) e * pf v (Nat.lcm d e)) =
    ∏ p ∈ W.primeFactors,
      (1 - v p * x p - v p * y p + v p * x p * y p) := by
  rw [finite_double_euler W hW]
  apply Finset.prod_congr rfl
  intro p hp
  ring

/-- On a squarefree divisor, putting a minus sign at every prime factor is
exactly the Möbius sign. -/
theorem pf_neg_eq_mobius (x : ℕ → K) {d : ℕ} (hd : Squarefree d) :
    pf (fun p => -x p) d = ((μ d : ℤ) : K) * pf x d := by
  have hcard : d.primeFactors.card = ArithmeticFunction.cardFactors d := by
    rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hd.ne_zero).1 hd),
      ArithmeticFunction.cardFactors_apply]
  rw [pf_of_ne_zero _ hd.ne_zero, Finset.prod_neg, hcard,
    ArithmeticFunction.moebius_apply_of_squarefree hd, Int.cast_pow, Int.cast_neg, Int.cast_one,
    pf_of_ne_zero x hd.ne_zero]

/-- Euler factorization with the genuine Möbius function and an arbitrary
multiplicative lcm density.  This is the finite analogue of GPY's
unweighted or reduced-root double Dirichlet series. -/
theorem finite_mobius_density_euler (W : ℕ) (hW : Squarefree W)
    (x y : ℕ → K) (ν : ArithmeticFunction K) (hν : ν.IsMultiplicative) :
    (∑ d ∈ W.divisors, ∑ e ∈ W.divisors,
      (((μ d : ℤ) : K) * pf x d) * (((μ e : ℤ) : K) * pf y e) * ν (Nat.lcm d e)) =
    ∏ p ∈ W.primeFactors, (1 - ν p * x p - ν p * y p + ν p * x p * y p) := by
  classical
  have hsum :
      (∑ d ∈ W.divisors, ∑ e ∈ W.divisors,
        (((μ d : ℤ) : K) * pf x d) * (((μ e : ℤ) : K) * pf y e) * ν (Nat.lcm d e)) =
      ∑ d ∈ W.divisors, ∑ e ∈ W.divisors,
        pf (fun p => -x p) d * pf (fun p => -y p) e * pf (fun p => ν p) (Nat.lcm d e) := by
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    have hds : Squarefree d := hW.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    have hes : Squarefree e := hW.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)
    have hls : Squarefree (Nat.lcm d e) := hW.squarefree_of_dvd
      (Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he))
    rw [pf_neg_eq_mobius x hds, pf_neg_eq_mobius y hes,
      pf_of_ne_zero _ hls.ne_zero, hν.prod_primeFactors hls]
  rw [hsum, finite_signed_euler W hW]

#print axioms pf_neg_eq_mobius
#print axioms finite_mobius_density_euler


#print axioms outer_factor
#print axioms finite_double_euler
#print axioms finite_signed_euler

#print axioms primeFactors_lcm
#print axioms sum_divisors_complement
#print axioms pf_lcm
#print axioms sum_second_divisor

end GPY.FiniteEuler
