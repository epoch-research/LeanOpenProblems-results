import Submission.Pigeonhole

/-!
# Factor-matching constructions for inverse totients

The multidimensional identity and the finite matching bounds are elementary.
They do not establish the open prime-density input discussed in the accompanying
`Research/Erdos821.md`.  All statements in this file are independent of
`Submission.Spec`.
-/

namespace Erdos821Matching
open Finset

/-- All prime labels along a bijective matching contribute the same totient. -/
theorem matching_totient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℕ) (σ : Equiv.Perm ι)
    (hprime : ∀ i, (a i * b (σ i) + 1).Prime)
    (hinj : Function.Injective (fun i => a i * b (σ i) + 1)) :
    Nat.totient (∏ i, (a i * b (σ i) + 1)) = (∏ i, a i) * ∏ i, b i := by
  classical
  let f : ι → ℕ := fun i => a i * b (σ i) + 1
  have hi : Set.InjOn f (↑(Finset.univ : Finset ι) : Set ι) := fun _ _ _ _ h => hinj h
  have hp : ∀ p ∈ (Finset.univ.image f), p.Prime := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hprime i
  have ht := Erdos821.Pigeonhole.totient_prime_product hp
  have hp1 : (Finset.univ.image f).prod id = ∏ i, f i := by
    simpa using (Finset.prod_image (f := id) hi)
  have hp2 : (Finset.univ.image f).prod (fun p => p - 1) = ∏ i, (f i - 1) := by
    simpa using (Finset.prod_image (f := fun p : ℕ => p - 1) hi)
  rw [hp1, hp2] at ht
  calc
    Nat.totient (∏ i, (a i * b (σ i) + 1)) = ∏ i, (f i - 1) := ht
    _ = ∏ i, (a i * b (σ i)) := by simp [f]
    _ = (∏ i, a i) * ∏ i, b (σ i) := Finset.prod_mul_distrib
    _ = (∏ i, a i) * ∏ i, b i := by rw [Equiv.prod_comp σ b]


/-- Multidimensional matching identity: each coordinate can be permuted
independently, provided the resulting labels are distinct primes. -/
theorem multifactor_matching_totient {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (a : κ → ι → ℕ) (σ : κ → Equiv.Perm ι)
    (hprime : ∀ i, ((∏ j, a j (σ j i)) + 1).Prime)
    (hinj : Function.Injective (fun i => (∏ j, a j (σ j i)) + 1)) :
    Nat.totient (∏ i, ((∏ j, a j (σ j i)) + 1)) = ∏ j, ∏ i, a j i := by
  classical
  let f : ι → ℕ := fun i => (∏ j, a j (σ j i)) + 1
  have hi : Set.InjOn f (↑(Finset.univ : Finset ι) : Set ι) := fun _ _ _ _ h => hinj h
  have hp : ∀ p ∈ (Finset.univ.image f), p.Prime := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hprime i
  have ht := Erdos821.Pigeonhole.totient_prime_product hp
  have hp1 : (Finset.univ.image f).prod id = ∏ i, f i := by
    simpa using (Finset.prod_image (f := id) hi)
  have hp2 : (Finset.univ.image f).prod (fun p => p - 1) = ∏ i, (f i - 1) := by
    simpa using (Finset.prod_image (f := fun p : ℕ => p - 1) hi)
  rw [hp1, hp2] at ht
  calc
    Nat.totient (∏ i, ((∏ j, a j (σ j i)) + 1)) = ∏ i, (f i - 1) := ht
    _ = ∏ i, ∏ j, a j (σ j i) := by simp [f]
    _ = ∏ j, ∏ i, a j (σ j i) := Finset.prod_comm
    _ = ∏ j, ∏ i, a j i := by
      apply Finset.prod_congr rfl
      intro j hj
      exact Equiv.prod_comp (σ j) (a j)


noncomputable def matchingProduct {ι : Type*} [Fintype ι]
    (a b : ι → ℕ) (σ : Equiv.Perm ι) : ℕ :=
  ∏ i, (a i * b (σ i) + 1)

/-- Unique factorization recovers the whole permutation from the product. -/
theorem matching_product_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℕ)
    (hp : ∀ i j, (a i * b j + 1).Prime)
    (hglobal : Function.Injective (fun ij : ι × ι => a ij.1 * b ij.2 + 1)) :
    Function.Injective (matchingProduct a b) := by
  classical
  let f : ι → ι → ℕ := fun i j => a i * b j + 1
  let setp : Equiv.Perm ι → Finset ℕ := fun σ => Finset.univ.image (fun i => f i (σ i))
  have hin : ∀ σ : Equiv.Perm ι, Function.Injective (fun i => f i (σ i)) := by
    intro σ i j hij
    exact congrArg Prod.fst (hglobal (a₁ := (i, σ i)) (a₂ := (j, σ j)) hij)
  have hpr : ∀ σ : Equiv.Perm ι, ∀ p ∈ setp σ, p.Prime := by
    intro σ p h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact hp i (σ i)
  have hfac : ∀ σ : Equiv.Perm ι, (matchingProduct a b σ).primeFactors = setp σ := by
    intro σ
    have h := Nat.primeFactors_prod (hpr σ)
    have heq : (setp σ).prod id = matchingProduct a b σ := by
      dsimp [setp, matchingProduct, f]
      exact Finset.prod_image (fun _ _ _ _ hij => hin σ hij)
    change ((setp σ).prod id).primeFactors = setp σ at h
    rwa [heq] at h
  intro σ τ heq
  have hsets : setp σ = setp τ := by rw [← hfac σ, ← hfac τ, heq]
  apply Equiv.ext
  intro i
  have hm : f i (σ i) ∈ setp σ := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [hsets] at hm
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp hm
  have hpairs : (j, τ j) = (i, σ i) := hglobal he
  have hji : j = i := congrArg Prod.fst hpairs
  have hs : τ j = σ i := congrArg Prod.snd hpairs
  subst j
  exact hs.symm

/-- An arbitrary family of matchings gives a common totient. A bound `R` on
product collisions is paid for only once, and doubling the odd inputs gives
a factor of two. -/
theorem matching_family_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℕ) (S : Finset (Equiv.Perm ι)) (R : ℕ)
    (hp : ∀ σ ∈ S, ∀ i, (a i * b (σ i) + 1).Prime)
    (hodd : ∀ σ ∈ S, ∀ i, Odd (a i * b (σ i) + 1))
    (hinj : ∀ σ ∈ S, Function.Injective (fun i => a i * b (σ i) + 1))
    (hcollision : ∀ m ∈ S.image (matchingProduct a b),
      (S.filter (fun σ => matchingProduct a b σ = m)).card ≤ R) :
    2 * S.card ≤ R *
      Erdos821.Pigeonhole.fiberCount ((∏ i, a i) * ∏ i, b i) := by
  classical
  let f := matchingProduct a b
  let A : Finset ℕ := S.image f
  let A2 : Finset ℕ := A.image (fun m => 2 * m)
  have hmapped : ∀ σ ∈ S, f σ ∈ A := fun _ hσ => Finset.mem_image_of_mem _ hσ
  have hS : S.card ≤ A.card * R := by
    calc
      S.card = ∑ m ∈ A, (S.filter (fun σ => f σ = m)).card :=
        Finset.card_eq_sum_card_fiberwise hmapped
      _ ≤ ∑ _m ∈ A, R := by
        apply Finset.sum_le_sum
        intro m hm
        exact hcollision m hm
      _ = A.card * R := by simp
  have hoddA : ∀ m ∈ A, Odd m := by
    intro m hm
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hm
    dsimp [f, matchingProduct]
    exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) (by norm_num)
      (fun i _ => hodd σ hσ i)
  have hdisj : Disjoint A A2 := by
    apply Finset.disjoint_left.mpr
    intro m hm hm2
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hm2
    have ho := hoddA m hm
    rcases ho with ⟨t, ht⟩
    omega
  have hcard2 : A2.card = A.card := by
    dsimp [A2]
    apply Finset.card_image_of_injective
    intro x y hxy
    change 2 * x = 2 * y at hxy
    omega
  have hsub : (↑(A ∪ A2) : Set ℕ) ⊆
      {m : ℕ | Nat.totient m = (∏ i, a i) * ∏ i, b i} := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hm
      exact matching_totient a b σ (hp σ hσ) (hinj σ hσ)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
      change Nat.totient (2 * u) = _
      rw [Nat.totient_two_mul_of_odd (hoddA u hu)]
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hu
      exact matching_totient a b σ (hp σ hσ) (hinj σ hσ)
  have hbound := Set.ncard_le_ncard hsub
    (Erdos821.Pigeonhole.fiber_finite ((∏ i, a i) * ∏ i, b i))
  rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, hcard2] at hbound
  change _ ≤ Erdos821.Pigeonhole.fiberCount _ at hbound
  calc
    2 * S.card ≤ 2 * (A.card * R) := Nat.mul_le_mul_left 2 hS
    _ = R * (A.card + A.card) := by ring
    _ ≤ R * Erdos821.Pigeonhole.fiberCount ((∏ i, a i) * ∏ i, b i) :=
      Nat.mul_le_mul_left R hbound

/-- A complete grid of pairwise distinct odd prime labels yields twice a
factorial many preimages of one explicit totient value. -/
theorem complete_grid_factorial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℕ)
    (hp : ∀ i j, (a i * b j + 1).Prime)
    (hodd : ∀ i j, Odd (a i * b j + 1))
    (hglobal : Function.Injective (fun ij : ι × ι => a ij.1 * b ij.2 + 1)) :
    2 * (Fintype.card ι).factorial ≤
      Erdos821.Pigeonhole.fiberCount ((∏ i, a i) * ∏ i, b i) := by
  classical
  let f := matchingProduct a b
  let A : Finset ℕ := Finset.univ.image f
  let A2 : Finset ℕ := A.image (fun m => 2 * m)
  have hf : Function.Injective f := matching_product_injective a b hp hglobal
  have hc : A.card = (Fintype.card ι).factorial := by
    dsimp [A]
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_perm]
  have hoddA : ∀ m ∈ A, Odd m := by
    intro m hm
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hm
    dsimp [f, matchingProduct]
    exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) (by norm_num)
      (fun i _ => hodd i (σ i))
  have hdisj : Disjoint A A2 := by
    apply Finset.disjoint_left.mpr
    intro m hm hm2
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hm2
    have ho := hoddA m hm
    rcases ho with ⟨t, ht⟩
    omega
  have hcard2 : A2.card = A.card := by
    dsimp [A2]
    apply Finset.card_image_of_injective
    intro x y hxy
    change 2 * x = 2 * y at hxy
    omega
  have hsub : (↑(A ∪ A2) : Set ℕ) ⊆
      {m : ℕ | Nat.totient m = (∏ i, a i) * ∏ i, b i} := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hm
      exact matching_totient a b σ (fun i => hp i (σ i)) (by
        intro i j hij
        exact congrArg Prod.fst (hglobal (a₁ := (i, σ i)) (a₂ := (j, σ j)) hij))
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
      change Nat.totient (2 * u) = _
      rw [Nat.totient_two_mul_of_odd (hoddA u hu)]
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hu
      exact matching_totient a b σ (fun i => hp i (σ i)) (by
        intro i j hij
        exact congrArg Prod.fst (hglobal (a₁ := (i, σ i)) (a₂ := (j, σ j)) hij))
  have hbound := Set.ncard_le_ncard hsub
    (Erdos821.Pigeonhole.fiber_finite ((∏ i, a i) * ∏ i, b i))
  rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, hcard2, hc] at hbound
  change 2 * (Fintype.card ι).factorial ≤ _
  change _ ≤ Erdos821.Pigeonhole.fiberCount _ at hbound
  omega


/-- A kernel-checked `3 × 3` prime grid supplies twelve distinct preimages
of the explicit value `4320`. -/
theorem grid_4320 : 12 ≤ Erdos821.Pigeonhole.fiberCount 4320 := by
  let a : Fin 3 → ℕ := ![2, 4, 10]
  let b : Fin 3 → ℕ := ![1, 3, 18]
  have hp : ∀ i j, (a i * b j + 1).Prime := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [a, b]
  have hodd : ∀ i j, Odd (a i * b j + 1) := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [a, b]
  have hglobal : Function.Injective (fun ij : Fin 3 × Fin 3 => a ij.1 * b ij.2 + 1) := by
    dsimp [Function.Injective, a, b]
    decide
  have h := complete_grid_factorial a b hp hodd hglobal
  norm_num [a, b, Fin.prod_univ_succ] at h ⊢
  exact h

#print axioms Erdos821Matching.grid_4320

#print axioms Erdos821Matching.matching_family_bound
#print axioms Erdos821Matching.multifactor_matching_totient
#print axioms Erdos821Matching.matching_totient
#print axioms Erdos821Matching.matching_product_injective
#print axioms Erdos821Matching.complete_grid_factorial
end Erdos821Matching
