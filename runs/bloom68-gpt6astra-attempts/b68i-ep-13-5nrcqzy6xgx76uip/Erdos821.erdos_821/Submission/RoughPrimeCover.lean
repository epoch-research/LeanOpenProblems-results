import Submission.PrimePairCertificate

/-!
# A finite cover of primes with nonsmooth predecessors

For `2 ≤ y` and `X ≤ A * y`, a prime `p ≤ X` with a prime divisor `q > y`
of `p - 1` has the form `a * q + 1`, where `a` is even, `2 ≤ a ≤ A`, and
`q ≤ X / a`. A finite union of images gives a cardinality bound without
assuming uniqueness of `q`. The prime-pair certificate then supplies finite,
conditional lower bounds for the number of smooth-predecessor primes.

These are finite reductions only. No asymptotic prime-distribution assertion
or solution of the original Erdős problem 821 is claimed or used.
-/

set_option autoImplicit false

namespace Erdos821.RoughPrimeCover

open Finset PrimePairCertificate

/-- Primes at most `X` all of whose predecessor's prime divisors are at most `y`.
In particular, `2` is included when `2 ≤ X`, even when `y = 0`. -/
noncomputable def smoothPrimes (X y : ℕ) : Finset ℕ := by
  classical
  exact (Nat.primesLE X).filter fun p => ∀ q, Nat.Prime q → q ∣ p - 1 → q ≤ y

/-- The complement of the smooth primes within the primes at most `X`. -/
noncomputable def roughPrimes (X y : ℕ) : Finset ℕ :=
  Nat.primesLE X \ smoothPrimes X y

@[simp] theorem mem_smoothPrimes {X y p : ℕ} :
    p ∈ smoothPrimes X y ↔
      p ≤ X ∧ Nat.Prime p ∧ ∀ q, Nat.Prime q → q ∣ p - 1 → q ≤ y := by
  classical
  simp [smoothPrimes, Nat.mem_primesLE, and_assoc]

@[simp] theorem mem_roughPrimes {X y p : ℕ} :
    p ∈ roughPrimes X y ↔
      p ≤ X ∧ Nat.Prime p ∧ ∃ q, Nat.Prime q ∧ q ∣ p - 1 ∧ y < q := by
  classical
  simp +contextual [roughPrimes, smoothPrimes, Nat.mem_primesLE, and_assoc]

@[simp] theorem two_mem_smoothPrimes (X y : ℕ) :
    2 ∈ smoothPrimes X y ↔ 2 ≤ X := by
  simp only [mem_smoothPrimes, Nat.prime_two, true_and]
  constructor
  · exact And.left
  · intro h
    exact ⟨h, fun q hq hd => (hq.not_dvd_one (by simpa using hd)).elim⟩

@[simp] theorem two_not_mem_roughPrimes (X y : ℕ) : 2 ∉ roughPrimes X y := by
  intro h
  obtain ⟨hX, hnot⟩ := mem_sdiff.mp h
  exact hnot ((two_mem_smoothPrimes X y).mpr (Nat.le_of_mem_primesLE hX))

/-- Exact partition, including the harmless prime `2` on the smooth side. -/
theorem card_smoothPrimes_add_card_roughPrimes (X y : ℕ) :
    (smoothPrimes X y).card + (roughPrimes X y).card = Nat.primeCounting X := by
  have hsub : smoothPrimes X y ⊆ Nat.primesLE X := by
    classical
    exact filter_subset _ _
  simpa only [roughPrimes, add_comm, Nat.primesLE_card_eq_primeCounting] using
    card_sdiff_add_card_eq_card hsub

/-- A rough prime has an even positive cofactor. The quotient is exact; there is
no uniqueness assertion about the large prime divisor. -/
theorem roughPrime_factorization (X y A p : ℕ) (hy : 2 ≤ y) (hX : X ≤ A * y)
    (hp : p ∈ roughPrimes X y) :
    ∃ a q : ℕ, Nat.Prime q ∧ y < q ∧ q ∣ p - 1 ∧ a = (p - 1) / q ∧
      Even a ∧ 2 ≤ a ∧ a ≤ A ∧ p = a * q + 1 ∧ q ≤ X / a := by
  obtain ⟨hpX, hprime, q, hq, hdvd, hyq⟩ := mem_roughPrimes.mp hp
  have hqle : q ≤ p - 1 := Nat.le_of_dvd (by have := hprime.two_le; omega) hdvd
  let a := (p - 1) / q
  have ha : 0 < a := Nat.div_pos hqle hq.pos
  have haq : a * q = p - 1 := Nat.div_mul_cancel hdvd
  have hpform : p = a * q + 1 := by have := hprime.two_le; omega
  have hevenprod : Even (a * q) := by
    rw [haq]
    exact hprime.even_sub_one (by omega)
  have heven : Even a := (Nat.even_mul.mp hevenprod).resolve_right (by
    intro he
    have := hq.even_iff.mp he
    omega)
  have ha2 : 2 ≤ a := by
    have ha1 : a ≠ 1 := fun h => Nat.not_even_one (h ▸ heven)
    omega
  have haA : a ≤ A := by
    apply Nat.le_of_mul_le_mul_right (c := y) _ (by omega)
    calc
      a * y ≤ a * q := Nat.mul_le_mul_left a hyq.le
      _ ≤ A * y := by omega
  have hqX : q ≤ X / a := (Nat.le_div_iff_mul_le ha).mpr (by
    rw [Nat.mul_comm]
    omega)
  exact ⟨a, q, hq, hyq, hdvd, rfl, heven, ha2, haA, hpform, hqX⟩

/-- A finite image cover: overcounting different divisors of the same predecessor
is allowed, and no marked divisor or uniqueness hypothesis is needed. -/
theorem roughPrimes_subset_biUnion (X y A : ℕ) (hy : 2 ≤ y) (hX : X ≤ A * y) :
    roughPrimes X y ⊆ ((Icc 1 A).filter Even).biUnion
      (fun a => (primePairs a (X / a)).image fun q => a * q + 1) := by
  classical
  intro p hp
  obtain ⟨a, q, hq, _, _, _, heven, ha2, haA, hpform, hqX⟩ :=
    roughPrime_factorization X y A p hy hX hp
  apply mem_biUnion.mpr
  refine ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, haA⟩, heven⟩, ?_⟩
  apply mem_image.mpr
  refine ⟨q, ?_, hpform.symm⟩
  simp only [primePairs, mem_filter, mem_Icc]
  exact ⟨⟨hq.one_le, hqX⟩, hq, hpform ▸ (mem_roughPrimes.mp hp).2.1⟩

/-- The exact finite reduction to the inclusive prime-pair counts from
`PrimePairCertificate`. The sum is over the even members of `[1,A]`. -/
theorem card_roughPrimes_le_sum (X y A : ℕ) (hy : 2 ≤ y) (hX : X ≤ A * y) :
    (roughPrimes X y).card ≤
      ∑ a ∈ (Icc 1 A).filter Even, primePairCount a (X / a) := by
  classical
  calc
    (roughPrimes X y).card ≤
        (((Icc 1 A).filter Even).biUnion
          (fun a => (primePairs a (X / a)).image fun q => a * q + 1)).card :=
      card_le_card (roughPrimes_subset_biUnion X y A hy hX)
    _ ≤ ∑ a ∈ (Icc 1 A).filter Even,
        ((primePairs a (X / a)).image fun q => a * q + 1).card := card_biUnion_le
    _ ≤ ∑ a ∈ (Icc 1 A).filter Even, primePairCount a (X / a) :=
      sum_le_sum fun _ _ => card_image_le

/-- Prime counting splits into the smooth primes and the prime-pair majorant. -/
theorem primeCounting_le_smooth_add_sum (X y A : ℕ) (hy : 2 ≤ y)
    (hX : X ≤ A * y) :
    Nat.primeCounting X ≤ (smoothPrimes X y).card +
      ∑ a ∈ (Icc 1 A).filter Even, primePairCount a (X / a) := by
  rw [← card_smoothPrimes_add_card_roughPrimes X y]
  exact Nat.add_le_add_left (card_roughPrimes_le_sum X y A hy hX) _

/-- Natural-number upper bounds on the pairs give a truncated lower bound. -/
theorem smoothPrimes_card_lower_nat (X y A : ℕ) (U : ℕ → ℕ)
    (hy : 2 ≤ y) (hX : X ≤ A * y)
    (hU : ∀ a ∈ (Icc 1 A).filter Even, primePairCount a (X / a) ≤ U a) :
    Nat.primeCounting X - ∑ a ∈ (Icc 1 A).filter Even, U a ≤
      (smoothPrimes X y).card := by
  have h := (primeCounting_le_smooth_add_sum X y A hy hX).trans
    (Nat.add_le_add_left (sum_le_sum hU) _)
  omega

/-- Arbitrary real upper bounds may be used, independently for each coefficient.
No sign assumption on `U` is necessary beyond its upper-bound property. -/
theorem primeCounting_le_smooth_add_of_pair_bounds (X y A : ℕ) (U : ℕ → ℝ)
    (hy : 2 ≤ y) (hX : X ≤ A * y)
    (hU : ∀ a ∈ (Icc 1 A).filter Even, (primePairCount a (X / a) : ℝ) ≤ U a) :
    (Nat.primeCounting X : ℝ) ≤ (smoothPrimes X y).card +
      ∑ a ∈ (Icc 1 A).filter Even, U a := by
  have h : (Nat.primeCounting X : ℝ) ≤ (smoothPrimes X y).card +
      ∑ a ∈ (Icc 1 A).filter Even, (primePairCount a (X / a) : ℝ) := by
    exact_mod_cast primeCounting_le_smooth_add_sum X y A hy hX
  exact h.trans (add_le_add le_rfl (sum_le_sum hU))

/-- A finite real-valued criterion for a prescribed smooth-prime cardinality. -/
theorem le_card_smoothPrimes_of_pair_bounds (X y A K : ℕ) (U : ℕ → ℝ)
    (hy : 2 ≤ y) (hX : X ≤ A * y)
    (hU : ∀ a ∈ (Icc 1 A).filter Even, (primePairCount a (X / a) : ℝ) ≤ U a)
    (hK : (K : ℝ) + (∑ a ∈ (Icc 1 A).filter Even, U a) ≤ Nat.primeCounting X) :
    K ≤ (smoothPrimes X y).card := by
  have h := primeCounting_le_smooth_add_of_pair_bounds X y A U hy hX hU
  exact_mod_cast (show (K : ℝ) ≤ (smoothPrimes X y).card by linarith)

/-- Sum of the existing finite sieve certificates, with a separate level,
divisor set, and real weight function for each even coefficient.
The factor `X / a` is natural-number division before coercion to `ℝ`. -/
noncomputable def pairCertificateSum (X A : ℕ) (z : ℕ → ℕ)
    (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ (Icc 1 A).filter Even,
    ((z a : ℝ) + (X / a : ℕ) * quadraticForm a (D a) (w a) + errorForm a (D a) (w a))

/-- The generic weighted prime-pair certificates summed over the cover.
Positivity of `a` follows from its membership in `[1,A]`. -/
theorem primeCounting_le_smooth_add_certificate (X y A : ℕ)
    (z : ℕ → ℕ) (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hy : 2 ≤ y) (hX : X ≤ A * y)
    (hD : ∀ a ∈ (Icc 1 A).filter Even, D a ⊆ Icc 1 (z a))
    (h1 : ∀ a ∈ (Icc 1 A).filter Even, 1 ∈ D a)
    (hw : ∀ a ∈ (Icc 1 A).filter Even, w a 1 = 1) :
    (Nat.primeCounting X : ℝ) ≤
      (smoothPrimes X y).card + pairCertificateSum X A z D w := by
  unfold pairCertificateSum
  apply primeCounting_le_smooth_add_of_pair_bounds X y A _ hy hX
  intro a ha
  exact primePairCount_le_certificate a (X / a) (z a) (D a) (w a)
    (mem_Icc.mp (mem_filter.mp ha).1).1 (hD a ha) (h1 a ha) (hw a ha)

/-- A real lower bound obtained by subtracting the finite certificate sum. -/
theorem smoothPrimes_card_lower_certificate (X y A : ℕ)
    (z : ℕ → ℕ) (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hy : 2 ≤ y) (hX : X ≤ A * y)
    (hD : ∀ a ∈ (Icc 1 A).filter Even, D a ⊆ Icc 1 (z a))
    (h1 : ∀ a ∈ (Icc 1 A).filter Even, 1 ∈ D a)
    (hw : ∀ a ∈ (Icc 1 A).filter Even, w a 1 = 1) :
    (Nat.primeCounting X : ℝ) - pairCertificateSum X A z D w ≤
      (smoothPrimes X y).card := by
  have h := primeCounting_le_smooth_add_certificate X y A z D w hy hX hD h1 hw
  linarith

/-- A finite weighted certificate for any prescribed smooth-prime cardinality. -/
theorem le_card_smoothPrimes_of_certificate (X y A K : ℕ)
    (z : ℕ → ℕ) (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hy : 2 ≤ y) (hX : X ≤ A * y)
    (hD : ∀ a ∈ (Icc 1 A).filter Even, D a ⊆ Icc 1 (z a))
    (h1 : ∀ a ∈ (Icc 1 A).filter Even, 1 ∈ D a)
    (hw : ∀ a ∈ (Icc 1 A).filter Even, w a 1 = 1)
    (hK : (K : ℝ) + pairCertificateSum X A z D w ≤ Nat.primeCounting X) :
    K ≤ (smoothPrimes X y).card := by
  have h := primeCounting_le_smooth_add_certificate X y A z D w hy hX hD h1 hw
  exact_mod_cast (show (K : ℝ) ≤ (smoothPrimes X y).card by linarith)

/-- Smooth-prime pool with `2` excluded, suitable for the hypotheses of
`Erdos821SplitPowerPool` at `X = B^R` and `y = B^S`. -/
noncomputable def P_smooth (X y : ℕ) : Finset ℕ := (smoothPrimes X y).erase 2

@[simp] theorem mem_P_smooth {X y p : ℕ} :
    p ∈ P_smooth X y ↔ Nat.Prime p ∧ 3 ≤ p ∧ p ≤ X ∧
      ∀ q, Nat.Prime q → q ∣ p - 1 → q ≤ y := by
  constructor
  · intro h
    obtain ⟨hp2, hp⟩ := mem_erase.mp h
    obtain ⟨hpX, hprime, hs⟩ := mem_smoothPrimes.mp hp
    exact ⟨hprime, by have := hprime.two_le; omega, hpX, hs⟩
  · rintro ⟨hprime, hp3, hpX, hs⟩
    exact mem_erase.mpr ⟨by omega, mem_smoothPrimes.mpr ⟨hpX, hprime, hs⟩⟩

/-- The size, primality and smoothness hypotheses for a finite prime pool. -/
theorem P_smooth_properties (X y : ℕ) :
    (∀ p ∈ P_smooth X y, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ X) ∧
      (∀ p ∈ P_smooth X y, ∀ q, Nat.Prime q → q ∣ p - 1 → q ≤ y) := by
  constructor
  · intro p hp
    obtain ⟨hprime, hp3, hpX, _⟩ := mem_P_smooth.mp hp
    exact ⟨hprime, hp3, hpX⟩
  · intro p hp
    exact (mem_P_smooth.mp hp).2.2.2

/-- Removing `2` loses exactly one prime when `2 ≤ X`. -/
theorem card_P_smooth_add_one (X y : ℕ) (hX : 2 ≤ X) :
    (P_smooth X y).card + 1 = (smoothPrimes X y).card :=
  card_erase_add_one ((two_mem_smoothPrimes X y).mpr hX)

/-- Uniform version, also covering `X = 0,1`. -/
theorem card_smoothPrimes_le_card_P_smooth_add_one (X y : ℕ) :
    (smoothPrimes X y).card ≤ (P_smooth X y).card + 1 := by
  by_cases h : 2 ∈ smoothPrimes X y
  · exact (card_erase_add_one h).symm.le
  · simp [P_smooth, erase_eq_of_notMem h]

/-- A cardinality certificate for the pool excluding `2`, from any real
prime-pair upper bounds. The extra `1` pays for removal of that prime. -/
theorem le_card_P_smooth_of_pair_bounds (X y A K : ℕ) (U : ℕ → ℝ)
    (hy : 2 ≤ y) (hX : X ≤ A * y)
    (hU : ∀ a ∈ (Icc 1 A).filter Even, (primePairCount a (X / a) : ℝ) ≤ U a)
    (hK : (K : ℝ) + 1 + (∑ a ∈ (Icc 1 A).filter Even, U a) ≤ Nat.primeCounting X) :
    K ≤ (P_smooth X y).card := by
  have hs := le_card_smoothPrimes_of_pair_bounds X y A (K + 1) U hy hX hU
    (by simpa only [Nat.cast_add, Nat.cast_one] using hK)
  have hcard := card_smoothPrimes_le_card_P_smooth_add_one X y
  omega

/-- The weighted version of the cardinality certificate for `P_smooth`.
For a split power pool take `K = B^(R-1)`, `X = B^R`, and `y = B^S`. -/
theorem le_card_P_smooth_of_certificate (X y A K : ℕ)
    (z : ℕ → ℕ) (D : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hy : 2 ≤ y) (hX : X ≤ A * y)
    (hD : ∀ a ∈ (Icc 1 A).filter Even, D a ⊆ Icc 1 (z a))
    (h1 : ∀ a ∈ (Icc 1 A).filter Even, 1 ∈ D a)
    (hw : ∀ a ∈ (Icc 1 A).filter Even, w a 1 = 1)
    (hK : (K : ℝ) + 1 + pairCertificateSum X A z D w ≤ Nat.primeCounting X) :
    K ≤ (P_smooth X y).card := by
  have hs := le_card_smoothPrimes_of_certificate X y A (K + 1) z D w hy hX hD h1 hw
    (by simpa only [Nat.cast_add, Nat.cast_one] using hK)
  have hcard := card_smoothPrimes_le_card_P_smooth_add_one X y
  omega

end Erdos821.RoughPrimeCover
