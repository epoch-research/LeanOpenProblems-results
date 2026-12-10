import Submission.Finite

/-!
# An exact common totient target for a finite prime antichain

Let `P` be a finite set of primes such that `p ∤ q - 1` for all `p, q ∈ P`.
Put `A = totientProduct P` and `R = primeProduct A.primeFactors`. Every subset
`S ⊆ P` gives the integer `R * totientProduct (P \ S) * primeProduct S`, whose
totient is exactly `R.totient * A`. The primes of `P` dividing this integer
are exactly the members of `S`, so the construction is injective.

In particular the common target has at least `2 ^ P.card` inverse totients.
Oddness is not needed: the results hold for any prime set with the stated
nondivisibility property, including the empty set. These are finite
construction results, not a resolution of the full Erdős 821 conjecture.
-/

set_option autoImplicit false

namespace Erdos821CommonTarget

open Erdos821Finite
open scoped BigOperators

/-! ## Multiplying by numbers supported on a fixed radical -/

/-- Multiplying the radical of positive `A` by a divisor of `A` does not
change its set of prime factors. -/
theorem primeFactors_radical_mul_of_dvd {A t : ℕ} (hA : 0 < A) (ht : t ∣ A) :
    (primeProduct A.primeFactors * t).primeFactors = A.primeFactors := by
  have hprime : ∀ p ∈ A.primeFactors, Nat.Prime p :=
    fun _ hp => Nat.prime_of_mem_primeFactors hp
  rw [Nat.primeFactors_mul (primeProduct_pos _ hprime).ne'
    (Nat.pos_of_dvd_of_pos ht hA).ne', primeFactors_primeProduct _ hprime]
  exact Finset.union_eq_left.mpr (Nat.primeFactors_mono ht hA.ne')

/-- On multiples of the radical by divisors of `A`, the totient scales
linearly. The proof uses Euler's product identity and cancels the radical. -/
theorem totient_radical_mul_of_dvd {A t : ℕ} (hA : 0 < A) (ht : t ∣ A) :
    Nat.totient (primeProduct A.primeFactors * t) =
      Nat.totient (primeProduct A.primeFactors) * t := by
  have hprime : ∀ p ∈ A.primeFactors, Nat.Prime p :=
    fun _ hp => Nat.prime_of_mem_primeFactors hp
  apply Nat.eq_of_mul_eq_mul_right (primeProduct_pos _ hprime)
  calc
    Nat.totient (primeProduct A.primeFactors * t) * primeProduct A.primeFactors =
        (primeProduct A.primeFactors * t) * totientProduct A.primeFactors := by
      have hEuler := Nat.totient_mul_prod_primeFactors (primeProduct A.primeFactors * t)
      rw [primeFactors_radical_mul_of_dvd hA ht] at hEuler
      exact hEuler
    _ = (Nat.totient (primeProduct A.primeFactors) * t) *
        primeProduct A.primeFactors := by
      rw [totient_primeProduct _ hprime]
      ac_rfl

/-! ## The explicit target and family -/

/-- The target `φ(rad(A)) * A`, where `A = ∏ p ∈ P, (p - 1)`. -/
def commonTarget (P : Finset ℕ) : ℕ :=
  Nat.totient (primeProduct (totientProduct P).primeFactors) * totientProduct P

/-- The preimage indexed by `S ⊆ P`. -/
def commonPreimage (P S : Finset ℕ) : ℕ :=
  primeProduct (totientProduct P).primeFactors * totientProduct (P \ S) * primeProduct S

/-- The finite family of preimages, indexed by all subsets of `P`. -/
def commonPreimages (P : Finset ℕ) : Finset ℕ :=
  P.powerset.image (commonPreimage P)

theorem totientProduct_dvd_of_subset {S P : Finset ℕ} (hS : S ⊆ P) :
    totientProduct S ∣ totientProduct P :=
  Finset.prod_dvd_prod_of_subset S P (fun p => p - 1) hS

/-- The antichain hypothesis makes every prime in `P` coprime to `A`. -/
theorem prime_coprime_totientProduct (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hanti : ∀ p ∈ P, ∀ q ∈ P, ¬ p ∣ q - 1) {p : ℕ} (hp : p ∈ P) :
    p.Coprime (totientProduct P) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact (hP p hp).coprime_iff_not_dvd.mpr (hanti p hp q hq)

/-- The part of a preimage not indexed by `S` is coprime to every prime of `P`. -/
theorem prime_coprime_commonPreimage_base (P S : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hanti : ∀ p ∈ P, ∀ q ∈ P, ¬ p ∣ q - 1) {p : ℕ} (hp : p ∈ P) :
    p.Coprime
      (primeProduct (totientProduct P).primeFactors * totientProduct (P \ S)) := by
  have hcop := prime_coprime_totientProduct P hP hanti hp
  exact (Nat.Coprime.of_dvd_right (Nat.prod_primeFactors_dvd _) hcop).mul_right
    (Nat.Coprime.of_dvd_right (totientProduct_dvd_of_subset Finset.sdiff_subset) hcop)

/-- Every constructed preimage is positive. -/
theorem commonPreimage_pos (P S : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hS : S ⊆ P) : 0 < commonPreimage P S := by
  unfold commonPreimage
  exact Nat.mul_pos
    (Nat.mul_pos
      (primeProduct_pos _ (fun _ hp => Nat.prime_of_mem_primeFactors hp))
      (totientProduct_pos _ (fun p hp => hP p (Finset.mem_sdiff.mp hp).1)))
    (primeProduct_pos _ (fun p hp => hP p (hS hp)))

/-- Exact prime support of the constructed integer. This identity itself
does not require the antichain hypothesis. -/
theorem primeFactors_commonPreimage (P S : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hS : S ⊆ P) :
    (commonPreimage P S).primeFactors = (totientProduct P).primeFactors ∪ S := by
  have hprimeS : ∀ p ∈ S, Nat.Prime p := fun p hp => hP p (hS hp)
  have hbase : 0 < primeProduct (totientProduct P).primeFactors *
      totientProduct (P \ S) :=
    Nat.mul_pos (primeProduct_pos _ (fun _ hp => Nat.prime_of_mem_primeFactors hp))
      (totientProduct_pos _ (fun p hp => hP p (Finset.mem_sdiff.mp hp).1))
  rw [commonPreimage, Nat.primeFactors_mul hbase.ne' (primeProduct_pos _ hprimeS).ne',
    primeFactors_radical_mul_of_dvd (totientProduct_pos P hP)
      (totientProduct_dvd_of_subset Finset.sdiff_subset),
    primeFactors_primeProduct S hprimeS]

/-- All subsets give exactly the same totient, with no pigeonhole loss. -/
theorem totient_commonPreimage (P S : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hanti : ∀ p ∈ P, ∀ q ∈ P, ¬ p ∣ q - 1) (hS : S ⊆ P) :
    Nat.totient (commonPreimage P S) = commonTarget P := by
  have hcop :
      (primeProduct (totientProduct P).primeFactors * totientProduct (P \ S)).Coprime
        (primeProduct S) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact (prime_coprime_commonPreimage_base P S hP hanti (hS hp)).symm
  rw [commonPreimage, Nat.totient_mul hcop,
    totient_radical_mul_of_dvd (totientProduct_pos P hP)
      (totientProduct_dvd_of_subset Finset.sdiff_subset),
    totient_primeProduct S (fun p hp => hP p (hS hp)), mul_assoc]
  have hsplit : totientProduct (P \ S) * totientProduct S = totientProduct P :=
    Finset.prod_sdiff hS
  rw [hsplit]
  rfl

/-- Membership of `S` can be read off from divisibility by the primes of `P`. -/
theorem prime_dvd_commonPreimage_iff (P S : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hanti : ∀ p ∈ P, ∀ q ∈ P, ¬ p ∣ q - 1) (hS : S ⊆ P)
    {p : ℕ} (hp : p ∈ P) : p ∣ commonPreimage P S ↔ p ∈ S := by
  rw [commonPreimage, (prime_coprime_commonPreimage_base P S hP hanti hp).dvd_mul_left]
  have hprimeS : ∀ q ∈ S, Nat.Prime q := fun q hq => hP q (hS hq)
  simpa only [primeFactors_primeProduct S hprimeS, hP p hp, true_and] using
    (Nat.mem_primeFactors_of_ne_zero (p := p) (primeProduct_pos S hprimeS).ne').symm

/-- Different subsets of `P` give different integers in the common fiber. -/
theorem commonPreimage_injOn_subsets (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hanti : ∀ p ∈ P, ∀ q ∈ P, ¬ p ∣ q - 1) :
    Set.InjOn (commonPreimage P) {S : Finset ℕ | S ⊆ P} := by
  intro S hS T hT hST
  apply Finset.ext
  intro p
  by_cases hp : p ∈ P
  · rw [← prime_dvd_commonPreimage_iff P S hP hanti hS hp,
      ← prime_dvd_commonPreimage_iff P T hP hanti hT hp, hST]
  · have hpS : p ∉ S := fun h => hp (hS h)
    have hpT : p ∉ T := fun h => hp (hT h)
    simp only [hpS, hpT]

/-! ## Exact cardinality and the common-target lower bound -/

/-- Every member of the finite family lies in the stated totient fiber. -/
theorem mem_commonPreimages_totient (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hanti : ∀ p ∈ P, ∀ q ∈ P, ¬ p ∣ q - 1)
    {m : ℕ} (hm : m ∈ commonPreimages P) : Nat.totient m = commonTarget P := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hm
  exact totient_commonPreimage P S hP hanti (Finset.mem_powerset.mp hS)

/-- The family has exactly one member for each subset, with no collisions. -/
theorem card_commonPreimages (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hanti : ∀ p ∈ P, ∀ q ∈ P, ¬ p ∣ q - 1) :
    (commonPreimages P).card = 2 ^ P.card := by
  unfold commonPreimages
  calc
    (P.powerset.image (commonPreimage P)).card = P.powerset.card := by
      apply Finset.card_image_of_injOn
      intro S hS T hT hST
      exact commonPreimage_injOn_subsets P hP hanti
        (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hT) hST
    _ = 2 ^ P.card := Finset.card_powerset P

/-- The explicit target has at least `2 ^ P.card` inverse totients. -/
theorem two_pow_card_le_gLocal_commonTarget (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hanti : ∀ p ∈ P, ∀ q ∈ P, ¬ p ∣ q - 1) :
    2 ^ P.card ≤ gLocal (commonTarget P) := by
  have hfilter :
      (commonPreimages P).filter (fun m => Nat.totient m = commonTarget P) =
        commonPreimages P :=
    Finset.filter_eq_self.mpr (fun _ hm => mem_commonPreimages_totient P hP hanti hm)
  have hbound := totient_fiber_card_le_gLocal (commonPreimages P) (commonTarget P)
  rwa [hfilter, card_commonPreimages P hP hanti] at hbound

/-- The explicit target is positive, including when `P` is empty. -/
theorem commonTarget_pos (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    0 < commonTarget P :=
  Nat.mul_pos
    (Nat.totient_pos.mpr
      (primeProduct_pos _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)))
    (totientProduct_pos P hP)

/-- An unconditional finite common-target construction for a prime antichain.
In particular this applies to any finite set of odd primes satisfying `hanti`. -/
theorem exists_common_target (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hanti : ∀ p ∈ P, ∀ q ∈ P, ¬ p ∣ q - 1) :
    ∃ N : ℕ, 0 < N ∧ 2 ^ P.card ≤ gLocal N :=
  ⟨commonTarget P, commonTarget_pos P hP, two_pow_card_le_gLocal_commonTarget P hP hanti⟩

/-! ## Size of the explicit target -/

/-- Since `rad(A) ∣ A` and `φ(rad(A)) ≤ rad(A)`, the target is at most `A²`. -/
theorem commonTarget_le_sq (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    commonTarget P ≤ (totientProduct P) ^ 2 := by
  calc
    commonTarget P ≤
        primeProduct (totientProduct P).primeFactors * totientProduct P :=
      Nat.mul_le_mul_right _ (Nat.totient_le _)
    _ ≤ totientProduct P * totientProduct P :=
      Nat.mul_le_mul_right _
        (Nat.le_of_dvd (totientProduct_pos P hP) (Nat.prod_primeFactors_dvd _))
    _ = (totientProduct P) ^ 2 := (pow_two _).symm

/-- Combining `N ≤ A²` with `totientProduct_le_pow`, namely `A ≤ X ^ P.card`. -/
theorem commonTarget_le_pow (P : Finset ℕ) (X : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hX : ∀ p ∈ P, p ≤ X) :
    commonTarget P ≤ X ^ (2 * P.card) := by
  calc
    commonTarget P ≤ (totientProduct P) ^ 2 := commonTarget_le_sq P hP
    _ ≤ (X ^ P.card) ^ 2 := Nat.pow_le_pow_left (totientProduct_le_pow P X hX) 2
    _ = X ^ (2 * P.card) := by rw [← pow_mul, Nat.mul_comm P.card 2]

/-- The common-target existence theorem retaining the bound in terms of `A`. -/
theorem exists_common_target_le_sq (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hanti : ∀ p ∈ P, ∀ q ∈ P, ¬ p ∣ q - 1) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (totientProduct P) ^ 2 ∧ 2 ^ P.card ≤ gLocal N :=
  ⟨commonTarget P, commonTarget_pos P hP, commonTarget_le_sq P hP,
    two_pow_card_le_gLocal_commonTarget P hP hanti⟩

/-- A bounded common target when all primes in the antichain are at most `X`. -/
theorem exists_common_target_le_pow (P : Finset ℕ) (X : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hanti : ∀ p ∈ P, ∀ q ∈ P, ¬ p ∣ q - 1) (hX : ∀ p ∈ P, p ≤ X) :
    ∃ N : ℕ, 0 < N ∧ N ≤ X ^ (2 * P.card) ∧ 2 ^ P.card ≤ gLocal N :=
  ⟨commonTarget P, commonTarget_pos P hP, commonTarget_le_pow P X hP hX,
    two_pow_card_le_gLocal_commonTarget P hP hanti⟩

end Erdos821CommonTarget
