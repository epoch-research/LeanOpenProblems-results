import Submission.Pigeonhole

/-!
# Joint totient and divisor-sum fibers

Finite, kernel-checked identities and a concrete pair of square outputs.
The analytic infinite-family result is explained separately in
`Research/Erdos821.md`.
-/

namespace Erdos821Power
open Finset
/-- For a squarefree prime product, sigma is the product of `p+1`. -/
theorem sigma_prime_product {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) :
    (ArithmeticFunction.sigma 1) (s.prod id) = s.prod (fun p => p + 1) := by
  have hc : (↑s : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp' q hq' hne
    exact (Nat.coprime_primes (hp p hp') (hp q hq')).mpr hne
  calc
    (ArithmeticFunction.sigma 1) (s.prod id) = s.prod (fun p => (ArithmeticFunction.sigma 1) p) :=
      ArithmeticFunction.IsMultiplicative.map_prod id ArithmeticFunction.isMultiplicative_sigma s hc
    _ = s.prod (fun p => p + 1) := by
      apply Finset.prod_congr rfl
      intro p hp'
      have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (hp p hp')
      simpa [Finset.sum_range_succ, add_comm] using h

/-- A product of distinct primes is squarefree. -/
theorem squarefree_prime_product {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) :
    Squarefree (s.prod id) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp' q hq' hne => ?_)
    (fun p hp' => (hp p hp').squarefree)
  simp only [Function.onFun, id_eq, ← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hp p hp') (hp q hq')).mpr hne

/-- Distinct prime subsets giving the same two shifted products give
squarefree joint preimages for Euler's totient and the divisor-sum function. -/
theorem joint_shifted_family_bound (P : Finset ℕ) (T : Finset (Finset ℕ)) (n v : ℕ)
    (hp : ∀ p ∈ P, p.Prime)
    (hsub : ∀ s ∈ T, s ⊆ P)
    (hminus : ∀ s ∈ T, s.prod (fun p => p - 1) = n)
    (hplus : ∀ s ∈ T, s.prod (fun p => p + 1) = v) :
    T.card ≤ {m : ℕ | Squarefree m ∧ Nat.totient m = n ∧
      (ArithmeticFunction.sigma 1) m = v}.ncard := by
  classical
  let f : Finset ℕ → ℕ := fun s => s.prod id
  let A : Finset ℕ := T.image f
  have hprime : ∀ s ∈ T, ∀ p ∈ s, p.Prime := by
    intro s hs p hps
    exact hp p (hsub s hs hps)
  have hf : Set.InjOn f ↑T := by
    intro s hs t ht hst
    calc
      s = (s.prod id).primeFactors := (Nat.primeFactors_prod (hprime s hs)).symm
      _ = (t.prod id).primeFactors := congrArg Nat.primeFactors hst
      _ = t := Nat.primeFactors_prod (hprime t ht)
  have hc : A.card = T.card := Finset.card_image_of_injOn hf
  have hsubFiber : (↑A : Set ℕ) ⊆
      {m : ℕ | Squarefree m ∧ Nat.totient m = n ∧ (ArithmeticFunction.sigma 1) m = v} := by
    intro m hm
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
    refine ⟨squarefree_prime_product (hprime s hs), ?_, ?_⟩
    · calc
        Nat.totient (f s) = s.prod (fun p => p - 1) :=
          Erdos821.Pigeonhole.totient_prime_product (hprime s hs)
        _ = n := hminus s hs
    · calc
        (ArithmeticFunction.sigma 1) (f s) = s.prod (fun p => p + 1) :=
          sigma_prime_product (hprime s hs)
        _ = v := hplus s hs
  have hfin : {m : ℕ | Squarefree m ∧ Nat.totient m = n ∧
      (ArithmeticFunction.sigma 1) m = v}.Finite :=
    (Erdos821.Pigeonhole.fiber_finite n).subset (by intro m hm; exact hm.2.1)
  have hbound := Set.ncard_le_ncard hsubFiber hfin
  rwa [Set.ncard_coe_finset, hc] at hbound

set_option maxRecDepth 8192 in
/-- Two different squarefree integers share a square totient and a square
sum-of-divisors value. -/
theorem joint_squares_concrete :
    2 ≤ {m : ℕ | Squarefree m ∧ Nat.totient m = 483840 ^ 2 ∧
      (ArithmeticFunction.sigma 1) m = 1128960 ^ 2}.ncard := by
  let P : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 29, 41, 97, 127, 4801}
  let T : Finset (Finset ℕ) := {
    {3, 5, 7, 17, 19, 29, 127, 4801},
    {3, 5, 11, 13, 19, 29, 41, 97, 127}}
  have hp : ∀ p ∈ P, p.Prime := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have ht : T.card = 2 := by decide
  have hsub : ∀ s ∈ T, s ⊆ P := by decide
  have hminus : ∀ s ∈ T, s.prod (fun p => p - 1) = 483840 ^ 2 := by decide
  have hplus : ∀ s ∈ T, s.prod (fun p => p + 1) = 1128960 ^ 2 := by decide
  have h := joint_shifted_family_bound P T (483840 ^ 2) (1128960 ^ 2)
    hp hsub hminus hplus
  rwa [ht] at h

#print axioms Erdos821Power.sigma_prime_product
#print axioms Erdos821Power.squarefree_prime_product
#print axioms Erdos821Power.joint_shifted_family_bound
#print axioms Erdos821Power.joint_squares_concrete
end Erdos821Power
