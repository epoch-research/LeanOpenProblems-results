import Submission.GPY.CollisionPowers
import Submission.GPY.DivisorSquareTail

/-!
# Squarefree-divisor expansion for collision weights

Expanding the finite large-prime product, each nonempty subset of primes
corresponds injectively to a squarefree divisor `m ≥ Y`.  This supplies the
crucial one-dimensional majorant `A^ω(m)/m` for the pair-collision tail.
-/

open Finset
open scoped BigOperators ArithmeticFunction.omega

namespace GPY.CollisionDivisors

open GPY.SingularCollision GPY.CollisionPowers GPY.DivisorSquareTail

/-- The usual squarefree divisor weight. -/
noncomputable def divisorWeight (A m : ℕ) : ℝ := ((A ^ ω m : ℕ) : ℝ) / (m : ℝ)

theorem divisorWeight_nonneg (A m : ℕ) : 0 ≤ divisorWeight A m := by
  unfold divisorWeight
  positivity

/-- Large squarefree divisors of a positive distance. -/
noncomputable def largeSquarefreeDivisors (Y d : ℕ) : Finset ℕ :=
  (Finset.Icc Y d).filter (fun m => Squarefree m ∧ m ∣ d)

/-- The distinct-prime-factor count is the cardinality of the prime-factor set. -/
theorem omega_eq_card_primeFactors (n : ℕ) : ω n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]

/-- A product of pairwise different prime numbers is squarefree. -/
theorem squarefree_prod_primes (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    Squarefree (∏ p ∈ t, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (ht p hp) (ht q hq)).mpr hpq
  · intro p hp
    exact (ht p hp).squarefree

/-- Each nonempty subset of large prime divisors gives a distinct large
squarefree divisor of `d`. -/
theorem nonempty_prime_subsets_image_subset (Y d : ℕ) (hY : 2 ≤ Y) (hd : 0 < d) :
    let P := d.primeFactors.filter (fun p => Y ≤ p)
    let T := P.powerset.erase ∅
    T.image (fun t => ∏ p ∈ t, p) ⊆ largeSquarefreeDivisors Y d := by
  classical
  dsimp only
  intro m hm
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
  have ht' := Finset.mem_erase.mp ht
  have hsubP : t ⊆ d.primeFactors.filter (fun p => Y ≤ p) := Finset.mem_powerset.mp ht'.2
  have hsub : t ⊆ d.primeFactors := hsubP.trans (Finset.filter_subset _ _)
  have hp (p : ℕ) (hp : p ∈ t) : p.Prime := Nat.prime_of_mem_primeFactors (hsub hp)
  have hsf : Squarefree (∏ p ∈ t, p) := squarefree_prod_primes t hp
  have hdvd : (∏ p ∈ t, p) ∣ d :=
    (Finset.prod_dvd_prod_of_subset t d.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd d)
  have hprodpos : 0 < ∏ p ∈ t, p :=
    Finset.prod_pos (fun p hp' => (hp p hp').pos)
  have hle : (∏ p ∈ t, p) ≤ d := Nat.le_of_dvd hd hdvd
  have hne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr ht'.1
  obtain ⟨p, hpT⟩ := hne
  have hpY : Y ≤ p := (Finset.mem_filter.mp (hsubP hpT)).2
  have hpdvd : p ∣ ∏ p ∈ t, p := Finset.dvd_prod_of_mem id hpT
  have hYprod : Y ≤ ∏ p ∈ t, p := hpY.trans (Nat.le_of_dvd hprodpos hpdvd)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hYprod, hle⟩, hsf, hdvd⟩

/-- Products of subsets of a fixed prime set determine the subsets uniquely. -/
theorem prime_subset_product_injOn (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) P.powerset := by
  intro t ht u hu htu
  have htP := Finset.mem_powerset.mp ht
  have huP := Finset.mem_powerset.mp hu
  have htprime : ∀ p ∈ t, p.Prime := fun p hp => hP p (htP hp)
  have huprime : ∀ p ∈ u, p.Prime := fun p hp => hP p (huP hp)
  have h := congrArg Nat.primeFactors htu
  simpa only [Nat.primeFactors_prod htprime, Nat.primeFactors_prod huprime] using h

/-- The weight contributed by a subset of distinct primes is the divisor
weight of its product. -/
theorem prod_prime_weights_eq_divisorWeight (A : ℕ) (t : Finset ℕ)
    (ht : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, ((A : ℝ) / (p : ℝ))) = divisorWeight A (∏ p ∈ t, p) := by
  have hω : ω (∏ p ∈ t, p) = t.card := by
    rw [omega_eq_card_primeFactors, Nat.primeFactors_prod ht]
  unfold divisorWeight
  rw [hω, Finset.prod_div_distrib, Finset.prod_const, Nat.cast_pow, Nat.cast_prod]

/-- Finite Euler expansion, with the empty subset removed and all other
terms majorized by large squarefree divisors. -/
theorem prime_product_sub_one_le_divisors (A Y d : ℕ) (hY : 2 ≤ Y) (hd : 0 < d) :
    (∏ p ∈ d.primeFactors.filter (fun p => Y ≤ p),
      (1 + (A : ℝ) / (p : ℝ))) - 1 ≤
      ∑ m ∈ largeSquarefreeDivisors Y d, divisorWeight A m := by
  classical
  let P := d.primeFactors.filter (fun p => Y ≤ p)
  let T := P.powerset.erase ∅
  let M : Finset ℕ → ℕ := fun t => ∏ p ∈ t, p
  let w : Finset ℕ → ℝ := fun t => ∏ p ∈ t, ((A : ℝ) / (p : ℝ))
  have hp (p : ℕ) (hp : p ∈ P) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have htprime (t : Finset ℕ) (ht : t ∈ T) : ∀ p ∈ t, p.Prime := by
    have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2
    exact fun p hpT => hp p (hsub hpT)
  have hinj : Set.InjOn M T :=
    (prime_subset_product_injOn P hp).mono (Finset.erase_subset _ _)
  have hsub : T.image M ⊆ largeSquarefreeDivisors Y d :=
    nonempty_prime_subsets_image_subset Y d hY hd
  have hsum : (∑ t ∈ T, w t) ≤ ∑ m ∈ largeSquarefreeDivisors Y d, divisorWeight A m := by
    calc
      _ = ∑ t ∈ T, divisorWeight A (M t) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact prod_prime_weights_eq_divisorWeight A t (htprime t ht)
      _ = ∑ m ∈ T.image M, divisorWeight A m := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun m hm hnot => divisorWeight_nonneg A m)
  have hsplit := Finset.sum_erase_add P.powerset w (show ∅ ∈ P.powerset by simp)
  have hprod : (∏ p ∈ P, (1 + (A : ℝ) / (p : ℝ))) = (∑ t ∈ T, w t) + 1 := by
    rw [Finset.prod_one_add]
    simpa [T, w] using hsplit.symm
  change (∏ p ∈ P, (1 + (A : ℝ) / (p : ℝ))) - 1 ≤ _
  rw [hprod]
  linarith

/-- A fixed power of a pair-collision weight is controlled by large
squarefree divisors.  This includes the diagonal `d = 0`. -/
theorem gapWeight_pow_sub_one_le_divisors (k n Y d : ℕ) (hY : 2 ≤ Y) :
    gapWeight k Y d ^ n - 1 ≤
      ∑ m ∈ largeSquarefreeDivisors Y d, divisorWeight (powerConstant k n) m := by
  by_cases hd : d = 0
  · subst d
    simp [gapWeight_zero, largeSquarefreeDivisors, Finset.Icc_eq_empty (by omega : ¬ Y ≤ 0)]
  · have hp := gapWeight_pow_le k n Y d
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have hs := prime_product_sub_one_le_divisors (powerConstant k n) Y d hY hdpos
    linarith

#print axioms omega_eq_card_primeFactors
#print axioms squarefree_prod_primes
#print axioms nonempty_prime_subsets_image_subset
#print axioms prime_subset_product_injOn
#print axioms prime_product_sub_one_le_divisors
#print axioms gapWeight_pow_sub_one_le_divisors

end GPY.CollisionDivisors
