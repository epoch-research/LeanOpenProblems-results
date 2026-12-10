import Submission.Finite

/-!
# Counting smooth totient products
-/

namespace Erdos821Smooth

open Erdos821Finite
open scoped BigOperators

/-! ## Exponent vectors and bounded smooth integers -/

/-- Every prime valuation is at most the base-two floor logarithm. The statement
also holds for nonprimes and for zero, since their factorization entries vanish. -/
theorem factorization_le_log_two (n q : ℕ) :
    n.factorization q ≤ Nat.log 2 n := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases hq : Nat.Prime q
  · apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    exact (Nat.pow_le_pow_left hq.two_le _).trans (Nat.ordProj_le q hn)
  · simp [Nat.factorization_eq_zero_of_not_prime n hq]

/-- A prime-divisor smoothness hypothesis implies containment of factorization
support, without requiring that every element of `Q` is prime. -/
theorem factorization_support_subset_of_prime_dvd_mem (Q : Finset ℕ) (n : ℕ)
    (hsmooth : ∀ q : ℕ, Nat.Prime q → q ∣ n → q ∈ Q) :
    n.factorization.support ⊆ Q := by
  intro q hq
  have h := Nat.mem_primeFactors.mp hq
  exact hsmooth q h.1 h.2.1

/-- Positive integers are determined by their exponent vectors on their support.
If the support lies in `Q` and each coordinate is at most `E`, there are at most
`(E + 1) ^ Q.card` different integers. -/
theorem card_le_pow_of_factorization_le (A Q : Finset ℕ) (E : ℕ)
    (hpos : ∀ n ∈ A, 0 < n)
    (hsupport : ∀ n ∈ A, n.factorization.support ⊆ Q)
    (hexp : ∀ n ∈ A, ∀ q ∈ Q, n.factorization q ≤ E) :
    A.card ≤ (E + 1) ^ Q.card := by
  classical
  let encode : A → (Q → Fin (E + 1)) := fun n q =>
    ⟨n.val.factorization q.val, Nat.lt_succ_of_le (hexp n.val n.property q.val q.property)⟩
  have hinj : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq (hpos a.val a.property).ne'
      (hpos b.val b.property).ne'
    intro q
    by_cases hq : q ∈ Q
    · exact congrArg Fin.val (congrFun hab ⟨q, hq⟩)
    · have ha : a.val.factorization q = 0 :=
        Finsupp.notMem_support_iff.mp (fun h => hq (hsupport a.val a.property h))
      have hb : b.val.factorization q = 0 :=
        Finsupp.notMem_support_iff.mp (fun h => hq (hsupport b.val b.property h))
      exact ha.trans hb.symm
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective encode hinj

/-- Support-form cardinality bound for any finite family of positive smooth
integers at most `N`. No positivity assumption on `N` is needed. -/
theorem card_bounded_smooth_le_of_support (A Q : Finset ℕ) (N : ℕ)
    (hpos : ∀ n ∈ A, 0 < n) (hbound : ∀ n ∈ A, n ≤ N)
    (hsupport : ∀ n ∈ A, n.factorization.support ⊆ Q) :
    A.card ≤ (Nat.log 2 N + 1) ^ Q.card := by
  apply card_le_pow_of_factorization_le A Q (Nat.log 2 N) hpos hsupport
  intro n hn q _
  exact (factorization_le_log_two n q).trans (Nat.log_mono_right (hbound n hn))

/-- Prime-divisor form of the general bounded-smooth cardinality lemma. -/
theorem card_bounded_smooth_le (A Q : Finset ℕ) (N : ℕ)
    (hpos : ∀ n ∈ A, 0 < n) (hbound : ∀ n ∈ A, n ≤ N)
    (hsmooth : ∀ n ∈ A, ∀ q : ℕ, Nat.Prime q → q ∣ n → q ∈ Q) :
    A.card ≤ (Nat.log 2 N + 1) ^ Q.card := by
  exact card_bounded_smooth_le_of_support A Q N hpos hbound
    (fun n hn => factorization_support_subset_of_prime_dvd_mem Q n (hsmooth n hn))

/-! ## Support and valuations of totient products -/

/-- A prime divisor of a product of predecessors divides one of the predecessors. -/
theorem totientProduct_prime_dvd_mem (S Q : Finset ℕ)
    (hsmooth : ∀ p ∈ S, ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ∈ Q)
    {q : ℕ} (hq : Nat.Prime q) (hdvd : q ∣ totientProduct S) : q ∈ Q := by
  obtain ⟨p, hp, hqp⟩ :=
    ((Nat.prime_iff.mp hq).dvd_finsetProd_iff (fun p : ℕ => p - 1)).mp hdvd
  exact hsmooth p hp q hq hqp

/-- The smoothness of each predecessor passes to every occurring totient value. -/
theorem mem_totientValues_prime_dvd_mem (P Q : Finset ℕ) (k : ℕ)
    (hsmooth : ∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ∈ Q)
    {n : ℕ} (hn : n ∈ totientValues P k)
    {q : ℕ} (hq : Nat.Prime q) (hdvd : q ∣ n) : q ∈ Q := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hn
  exact totientProduct_prime_dvd_mem S Q
    (fun p hp => hsmooth p ((Finset.mem_powersetCard.mp hS).1 hp)) hq hdvd

/-- Sum the valuations of the nonzero factors `p - 1`, rather than incorrectly
bounding a floor logarithm of a product by the sum of the floor logarithms. -/
theorem factorization_totientProduct_le (S : Finset ℕ) (X q : ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hX : ∀ p ∈ S, p ≤ X) :
    (totientProduct S).factorization q ≤ S.card * Nat.log 2 X := by
  unfold totientProduct
  rw [Nat.factorization_prod_apply
    (fun p hp => (Nat.sub_pos_of_lt (hS p hp).one_lt).ne')]
  calc
    ∑ p ∈ S, (p - 1).factorization q ≤ ∑ _p ∈ S, Nat.log 2 X := by
      apply Finset.sum_le_sum
      intro p hp
      exact (factorization_le_log_two (p - 1) q).trans
        (Nat.log_mono_right ((Nat.sub_le p 1).trans (hX p hp)))
    _ = S.card * Nat.log 2 X := by simp

/-- Every exponent of an occurring totient is at most `k * Nat.log 2 X`. -/
theorem mem_totientValues_factorization_le (P : Finset ℕ) (k X : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hX : ∀ p ∈ P, p ≤ X)
    {n : ℕ} (hn : n ∈ totientValues P k) (q : ℕ) :
    n.factorization q ≤ k * Nat.log 2 X := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
  simpa only [hcard] using factorization_totientProduct_le S X q
    (fun p hp => hP p (hsub hp)) (fun p hp => hX p (hsub hp))

/-! ## Explicit bounds for finitely supported smooth totients -/

/-- The general bounded-smooth lemma applied with `N = X ^ k`. -/
theorem card_totientValues_le_log_pow (P Q : Finset ℕ) (k X : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hX : ∀ p ∈ P, p ≤ X)
    (hsmooth : ∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ∈ Q) :
    (totientValues P k).card ≤ (Nat.log 2 (X ^ k) + 1) ^ Q.card := by
  apply card_bounded_smooth_le (totientValues P k) Q (X ^ k)
  · exact fun n hn => (mem_totientValues_bounds P k X hP hX hn).1
  · exact fun n hn => (mem_totientValues_bounds P k X hP hX hn).2
  · exact fun _ hn _ hq hdvd =>
      mem_totientValues_prime_dvd_mem P Q k hsmooth hn hq hdvd

/-- The preferred logarithmic bound, using the sum of the individual valuations.
This holds even for `k > P.card`, and needs no assumptions on `X` or `Q` beyond
the displayed hypotheses. -/
theorem card_totientValues_le (P Q : Finset ℕ) (k X : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hX : ∀ p ∈ P, p ≤ X)
    (hsmooth : ∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ∈ Q) :
    (totientValues P k).card ≤ (k * Nat.log 2 X + 1) ^ Q.card := by
  apply card_le_pow_of_factorization_le (totientValues P k) Q (k * Nat.log 2 X)
  · exact fun n hn => (mem_totientValues_bounds P k X hP hX hn).1
  · intro n hn
    exact factorization_support_subset_of_prime_dvd_mem Q n
      (fun _ hq hdvd => mem_totientValues_prime_dvd_mem P Q k hsmooth hn hq hdvd)
  · exact fun _ hn q _ => mem_totientValues_factorization_le P k X hP hX hn q

/-- Insert the explicit smooth-value bound into the finite inverse-totient
pigeonhole theorem. The resulting denominator is `(k * Nat.log 2 X + 1)^|Q|`. -/
theorem exists_large_inverse_totient_smooth (P Q : Finset ℕ) (k X : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hX : ∀ p ∈ P, p ≤ X)
    (hk : k ≤ P.card)
    (hsmooth : ∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ∈ Q) :
    ∃ n ∈ totientValues P k,
      0 < n ∧ n ≤ X ^ k ∧
        P.card.choose k ≤ (k * Nat.log 2 X + 1) ^ Q.card * gLocal n := by
  exact exists_large_inverse_totient P k X ((k * Nat.log 2 X + 1) ^ Q.card)
    hP hX hk (card_totientValues_le P Q k X hP hX hsmooth)

/-- Alternative pigeonhole bound using the logarithm of the whole size bound. -/
theorem exists_large_inverse_totient_smooth_log_pow (P Q : Finset ℕ) (k X : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hX : ∀ p ∈ P, p ≤ X)
    (hk : k ≤ P.card)
    (hsmooth : ∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ∈ Q) :
    ∃ n ∈ totientValues P k,
      0 < n ∧ n ≤ X ^ k ∧
        P.card.choose k ≤ (Nat.log 2 (X ^ k) + 1) ^ Q.card * gLocal n := by
  exact exists_large_inverse_totient P k X ((Nat.log 2 (X ^ k) + 1) ^ Q.card)
    hP hX hk (card_totientValues_le_log_pow P Q k X hP hX hsmooth)

/-! ## A numerical cutoff for prime divisors -/

/-- For prime divisors at most `Y`, take `Q = Nat.primesLE Y`. Mathlib's
`Nat.primeCounting Y` counts exactly the primes at most `Y`. -/
theorem card_bounded_smooth_le_of_prime_dvd_le (A : Finset ℕ) (N Y : ℕ)
    (hpos : ∀ n ∈ A, 0 < n) (hbound : ∀ n ∈ A, n ≤ N)
    (hsmooth : ∀ n ∈ A, ∀ q : ℕ, Nat.Prime q → q ∣ n → q ≤ Y) :
    A.card ≤ (Nat.log 2 N + 1) ^ Nat.primeCounting Y := by
  simpa only [Nat.primesLE_card_eq_primeCounting] using
    card_bounded_smooth_le A (Nat.primesLE Y) N hpos hbound
      (fun n hn q hq hdvd => Nat.mem_primesLE.mpr ⟨hsmooth n hn q hq hdvd, hq⟩)

/-- Explicit totient-value bound when every prime divisor of every `p - 1` is
at most `Y`. The exponent is the exact number of primes at most `Y`. -/
theorem card_totientValues_le_of_prime_dvd_le (P : Finset ℕ) (k X Y : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hX : ∀ p ∈ P, p ≤ X)
    (hsmooth : ∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ≤ Y) :
    (totientValues P k).card ≤ (k * Nat.log 2 X + 1) ^ Nat.primeCounting Y := by
  simpa only [Nat.primesLE_card_eq_primeCounting] using
    card_totientValues_le P (Nat.primesLE Y) k X hP hX
      (fun p hp q hq hdvd => Nat.mem_primesLE.mpr ⟨hsmooth p hp q hq hdvd, hq⟩)

/-- The inverse-totient consequence for a numerical smoothness cutoff. -/
theorem exists_large_inverse_totient_of_prime_dvd_le (P : Finset ℕ) (k X Y : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hX : ∀ p ∈ P, p ≤ X)
    (hk : k ≤ P.card)
    (hsmooth : ∀ p ∈ P, ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → q ≤ Y) :
    ∃ n ∈ totientValues P k,
      0 < n ∧ n ≤ X ^ k ∧
        P.card.choose k ≤ (k * Nat.log 2 X + 1) ^ Nat.primeCounting Y * gLocal n := by
  exact exists_large_inverse_totient P k X
    ((k * Nat.log 2 X + 1) ^ Nat.primeCounting Y) hP hX hk
    (card_totientValues_le_of_prime_dvd_le P k X Y hP hX hsmooth)

/-! ## Axiom audit -/


end Erdos821Smooth
