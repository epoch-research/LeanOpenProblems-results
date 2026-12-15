import Submission.Maynard.OutsiderDistance
import Submission.GPY.CollisionAverage

/-!
# Coprime large-prime divisor majorants

The outside-shift distance weights admit a squarefree divisor expansion
whose moduli are coprime to the primorial wheel.  The latter condition is
essential for obtaining the correct reduced-residue density by CRT.
-/

open Finset
open scoped BigOperators

namespace Maynard.OutsiderDivisors

open GPY.SingularCollision GPY.CollisionPowers GPY.CollisionDivisors

/-- A product of factors at least one has square bounded by one plus the
sum of fixed-power excesses of the individual factors. -/
theorem prod_sq_le_one_add_sum_pow_sub_one {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    (∏ i ∈ s, f i) ^ 2 ≤ 1 + ∑ i ∈ s, (f i ^ (2 * s.card) - 1) := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s f hs
    have hfm : 1 ≤ f m := hf m hm
    have hp : 1 ≤ ∏ i ∈ s, f i := Finset.one_le_prod hf
    have hprod : (∏ i ∈ s, f i) ≤ f m ^ s.card := by
      calc
        _ ≤ ∏ _i ∈ s, f m := by
          apply Finset.prod_le_prod (fun i hi => by linarith [hf i hi])
          intro i hi
          exact hmax i hi
        _ = _ := Finset.prod_const _
    have hsq : (∏ i ∈ s, f i) ^ 2 ≤ f m ^ (2 * s.card) := by
      have heq : f m ^ (2 * s.card) = (f m ^ s.card) ^ 2 := by
        rw [Nat.mul_comm, pow_mul]
      rw [heq]
      exact (sq_le_sq₀ (by linarith) (by positivity)).2 hprod
    have hsum : f m ^ (2 * s.card) - 1 ≤ ∑ i ∈ s, (f i ^ (2 * s.card) - 1) := by
      apply Finset.single_le_sum (fun i hi => ?_) hm
      exact sub_nonneg.mpr (one_le_pow₀ (hf i hi))
    linarith
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he]

/-- Large squarefree distance divisors, further restricted to be coprime
to the primorial through `D`. -/
noncomputable def coprimeLargeDivisors (D d : ℕ) : Finset ℕ :=
  (largeSquarefreeDivisors (D + 1) d).filter (fun m => Nat.Coprime (primorial D) m)

/-- Every nonempty subset of primes above the wheel cutoff gives one of
the coprime large divisors. -/
theorem prime_subsets_coprime_image_subset (D d : ℕ) (hD : 1 ≤ D) (hd : 0 < d) :
    let P := d.primeFactors.filter (fun p => D + 1 ≤ p)
    let T := P.powerset.erase ∅
    T.image (fun t => ∏ p ∈ t, p) ⊆ coprimeLargeDivisors D d := by
  classical
  dsimp only
  intro m hm
  have hmBase := nonempty_prime_subsets_image_subset (D + 1) d (by omega) hd hm
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
  have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2
  have hcop : Nat.Coprime (primorial D) (∏ p ∈ t, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    have hpP := Finset.mem_filter.mp (hsub hp)
    have hpprime := Nat.prime_of_mem_primeFactors hpP.1
    apply Nat.Coprime.symm
    apply hpprime.coprime_iff_not_dvd.mpr
    intro hpd
    have := hpprime.dvd_primorial_iff.mp hpd
    omega
  exact Finset.mem_filter.mpr ⟨hmBase, hcop⟩

/-- Euler expansion with all divisor moduli coprime to the primorial. -/
theorem prime_product_sub_one_le_coprime_divisors (A D d : ℕ)
    (hD : 1 ≤ D) (hd : 0 < d) :
    (∏ p ∈ d.primeFactors.filter (fun p => D + 1 ≤ p),
      (1 + (A : ℝ) / (p : ℝ))) - 1 ≤
      ∑ m ∈ coprimeLargeDivisors D d, divisorWeight A m := by
  classical
  let P := d.primeFactors.filter (fun p => D + 1 ≤ p)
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
  have hsub : T.image M ⊆ coprimeLargeDivisors D d :=
    prime_subsets_coprime_image_subset D d hD hd
  have hsum : (∑ t ∈ T, w t) ≤ ∑ m ∈ coprimeLargeDivisors D d, divisorWeight A m := by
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

/-- Powers of the distance weight have a coprime large-divisor majorant,
including at distance zero. -/
theorem gapWeight_pow_sub_one_le_coprime_divisors (k n D d : ℕ) (hD : 1 ≤ D) :
    gapWeight k (D + 1) d ^ n - 1 ≤
      ∑ m ∈ coprimeLargeDivisors D d, divisorWeight (powerConstant k n) m := by
  by_cases hd : d = 0
  · subst d
    simp [gapWeight_zero, coprimeLargeDivisors, largeSquarefreeDivisors,
      Finset.Icc_eq_empty (by omega : ¬ D + 1 ≤ 0)]
  · have hp := gapWeight_pow_le k n (D + 1) d
    have hs := prime_product_sub_one_le_coprime_divisors (powerConstant k n) D d hD
      (Nat.pos_of_ne_zero hd)
    linarith

#print axioms prod_sq_le_one_add_sum_pow_sub_one
#print axioms prime_subsets_coprime_image_subset
#print axioms prime_product_sub_one_le_coprime_divisors
#print axioms gapWeight_pow_sub_one_le_coprime_divisors

end Maynard.OutsiderDivisors
