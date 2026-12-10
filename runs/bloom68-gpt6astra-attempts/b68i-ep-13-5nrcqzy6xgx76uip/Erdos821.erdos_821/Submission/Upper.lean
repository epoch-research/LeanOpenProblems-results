import Submission.Finite

/-!
# Support uniqueness and upper bounds for inverse totients
-/

set_option autoImplicit false

namespace Erdos821Upper

open Erdos821Finite
open scoped BigOperators

/-! ## Exact uniqueness and reconstruction from the prime support -/

theorem totientProduct_primeFactors_pos (m : ℕ) :
    0 < totientProduct m.primeFactors :=
  totientProduct_pos _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)

/-- Euler's product identity, in the notation of `Erdos821Finite`. -/
theorem totient_mul_primeProduct (m : ℕ) :
    m.totient * primeProduct m.primeFactors = m * totientProduct m.primeFactors :=
  Nat.totient_mul_prod_primeFactors m

/-- An exact reconstruction formula. It also holds at `m = 0`. -/
theorem eq_totient_mul_primeProduct_div (m : ℕ) :
    m = m.totient * primeProduct m.primeFactors / totientProduct m.primeFactors := by
  rw [totient_mul_primeProduct, Nat.mul_div_cancel _ (totientProduct_primeFactors_pos m)]

/-- The totient and the set of prime factors uniquely determine an integer.
No positivity hypothesis is needed, so in particular this applies to positive integers. -/
theorem eq_of_totient_eq_primeFactors_eq {a b : ℕ}
    (hφ : a.totient = b.totient) (hS : a.primeFactors = b.primeFactors) : a = b := by
  calc
    a = a.totient * primeProduct a.primeFactors / totientProduct a.primeFactors :=
      eq_totient_mul_primeProduct_div a
    _ = b.totient * primeProduct b.primeFactors / totientProduct b.primeFactors := by
      rw [hφ, hS]
    _ = b := (eq_totient_mul_primeProduct_div b).symm

theorem totient_primeFactors_injective :
    Function.Injective (fun m : ℕ => (m.totient, m.primeFactors)) := by
  intro a b h
  exact eq_of_totient_eq_primeFactors_eq (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Prime support is injective on each full totient fiber. -/
theorem primeFactors_injOn_totient_fiber (n : ℕ) :
    Set.InjOn Nat.primeFactors {m : ℕ | m.totient = n} := by
  intro a ha b hb hS
  exact eq_of_totient_eq_primeFactors_eq (ha.trans hb.symm) hS

/-- The support weight always divides the totient. -/
theorem totientProduct_primeFactors_dvd (m : ℕ) :
    totientProduct m.primeFactors ∣ m.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_left _ _

/-! ## The finite candidate-prime set -/

/-- For positive `n`, exactly the primes `p` for which `p - 1 ∣ n`. -/
def candidatePrimes (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 2)).filter (fun p => p.Prime ∧ p - 1 ∣ n)

theorem candidate_prime_le {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hd : p - 1 ∣ n) : p ≤ n + 1 := by
  have hpred := Nat.le_of_dvd hn hd
  have hp2 := hp.two_le
  omega

@[simp] theorem mem_candidatePrimes {n p : ℕ} (hn : 0 < n) :
    p ∈ candidatePrimes n ↔ p.Prime ∧ p - 1 ∣ n := by
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).2
  · rintro ⟨hp, hd⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by have := candidate_prime_le hn hp hd; omega), hp, hd⟩

theorem candidatePrimes_prime {n p : ℕ} (hp : p ∈ candidatePrimes n) : p.Prime :=
  (Finset.mem_filter.mp hp).2.1

theorem candidatePrimes_coe (n : ℕ) (hn : 0 < n) :
    (↑(candidatePrimes n) : Set ℕ) = {p : ℕ | p.Prime ∧ p - 1 ∣ n} := by
  ext p
  exact mem_candidatePrimes hn

theorem candidate_set_finite (n : ℕ) (hn : 0 < n) :
    {p : ℕ | p.Prime ∧ p - 1 ∣ n}.Finite := by
  rw [← candidatePrimes_coe n hn]
  exact (candidatePrimes n).finite_toSet

/-- Every prime in a preimage's support is a candidate prime. -/
theorem primeFactors_subset_candidatePrimes {m n : ℕ} (hn : 0 < n)
    (hm : m.totient = n) : m.primeFactors ⊆ candidatePrimes n := by
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  apply (mem_candidatePrimes hn).mpr
  refine ⟨hprime, ?_⟩
  have hd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
  rwa [Nat.totient_prime hprime, hm] at hd

/-- Necessary support conditions for every preimage of a positive totient. -/
theorem preimage_support_constraints {m n : ℕ} (hn : 0 < n)
    (hm : m.totient = n) :
    m.primeFactors ⊆ candidatePrimes n ∧
      totientProduct m.primeFactors ∣ n ∧
      0 < totientProduct m.primeFactors ∧ totientProduct m.primeFactors ≤ n := by
  have hd : totientProduct m.primeFactors ∣ n := by
    simpa only [hm] using totientProduct_primeFactors_dvd m
  exact ⟨primeFactors_subset_candidatePrimes hn hm, hd,
    totientProduct_primeFactors_pos m, Nat.le_of_dvd hn hd⟩

/-! ## Exact support counting and finite upper bounds -/

/-- The full, finite totient fiber, using `Erdos821Finite.fiber_finite`. -/
noncomputable def totientFiber (n : ℕ) : Finset ℕ := (fiber_finite n).toFinset

@[simp] theorem mem_totientFiber {m n : ℕ} : m ∈ totientFiber n ↔ m.totient = n := by
  simp [totientFiber]

@[simp] theorem card_totientFiber (n : ℕ) : (totientFiber n).card = gLocal n :=
  (Set.ncard_eq_toFinset_card _ (fiber_finite n)).symm

/-- The supports actually realized in the full totient fiber. -/
noncomputable def fiberSupports (n : ℕ) : Finset (Finset ℕ) :=
  (totientFiber n).image Nat.primeFactors

/-- Exact counting by support: there is no multiplicity lost by forgetting exponents. -/
theorem card_fiberSupports (n : ℕ) : (fiberSupports n).card = gLocal n := by
  unfold fiberSupports
  rw [Finset.card_image_of_injOn, card_totientFiber]
  intro a ha b hb hS
  exact eq_of_totient_eq_primeFactors_eq
    ((mem_totientFiber.mp ha).trans (mem_totientFiber.mp hb).symm) hS

/-- A computable family containing every possible support for a positive totient. -/
def divisorSupports (n : ℕ) : Finset (Finset ℕ) :=
  (candidatePrimes n).powerset.filter (fun S => totientProduct S ∣ n)

@[simp] theorem mem_divisorSupports {n : ℕ} {S : Finset ℕ} :
    S ∈ divisorSupports n ↔ S ⊆ candidatePrimes n ∧ totientProduct S ∣ n := by
  simp [divisorSupports]

theorem fiberSupports_subset_divisorSupports {n : ℕ} (hn : 0 < n) :
    fiberSupports n ⊆ divisorSupports n := by
  intro S hS
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hS
  have h := preimage_support_constraints hn (mem_totientFiber.mp hm)
  exact mem_divisorSupports.mpr ⟨h.1, h.2.1⟩

/-- The support-injection bound, retaining the useful divisibility condition. -/
theorem gLocal_le_card_divisorSupports {n : ℕ} (hn : 0 < n) :
    gLocal n ≤ (divisorSupports n).card := by
  rw [← card_fiberSupports]
  exact Finset.card_le_card (fiberSupports_subset_divisorSupports hn)

/-- In particular, at most one preimage occurs for each subset of candidate primes. -/
theorem gLocal_le_two_pow_card_candidatePrimes {n : ℕ} (hn : 0 < n) :
    gLocal n ≤ 2 ^ (candidatePrimes n).card := by
  calc
    gLocal n ≤ (divisorSupports n).card := gLocal_le_card_divisorSupports hn
    _ ≤ ((candidatePrimes n).powerset).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = 2 ^ (candidatePrimes n).card := Finset.card_powerset _

/-! ## Real Rankin bounds -/

/-- Real powers of the support weight factor into the individual prime weights. -/
theorem totientProduct_rpow_neg (S : Finset ℕ) (s : ℝ) :
    (totientProduct S : ℝ) ^ (-s) = ∏ p ∈ S, ((p - 1 : ℕ) : ℝ) ^ (-s) := by
  rw [totientProduct, Nat.cast_prod]
  exact (Real.finsetProd_rpow S _ (fun p _ => Nat.cast_nonneg (p - 1)) (-s)).symm

/-- The finite Euler-product expansion over all subsets of a prime set.
This identity in fact holds for any finite set of naturals. -/
theorem sum_support_weights_eq_product (P : Finset ℕ) (s : ℝ) :
    (∑ S ∈ P.powerset, (totientProduct S : ℝ) ^ (-s)) =
      ∏ p ∈ P, (1 + ((p - 1 : ℕ) : ℝ) ^ (-s)) := by
  simp_rw [totientProduct_rpow_neg]
  exact (Finset.prod_one_add P).symm

/-- If a support weight divides positive `n`, its Rankin weight is at least one. -/
theorem one_le_rankin_weight {n : ℕ} (hn : 0 < n) {S : Finset ℕ}
    (hS : S ∈ divisorSupports n) (s : ℝ) (hs : 0 ≤ s) :
    1 ≤ (n : ℝ) ^ s * (totientProduct S : ℝ) ^ (-s) := by
  obtain ⟨hsub, hd⟩ := mem_divisorSupports.mp hS
  have hW : 0 < totientProduct S :=
    totientProduct_pos S (fun p hp => candidatePrimes_prime (hsub hp))
  have hWR : 0 < (totientProduct S : ℝ) := Nat.cast_pos.mpr hW
  have hle : (totientProduct S : ℝ) ^ s ≤ (n : ℝ) ^ s :=
    Real.rpow_le_rpow hWR.le (Nat.cast_le.mpr (Nat.le_of_dvd hn hd)) hs
  rw [Real.rpow_neg (Nat.cast_nonneg _) s, ← div_eq_mul_inv]
  exact (one_le_div (Real.rpow_pos_of_pos hWR s)).mpr hle

/-- A stronger Rankin bound retaining the divisibility restriction on supports. -/
theorem gLocal_le_rankin_sum {n : ℕ} (hn : 0 < n) (s : ℝ) (hs : 0 ≤ s) :
    (gLocal n : ℝ) ≤ (n : ℝ) ^ s *
      ∑ S ∈ divisorSupports n, (totientProduct S : ℝ) ^ (-s) := by
  calc
    (gLocal n : ℝ) ≤ ((divisorSupports n).card : ℝ) :=
      Nat.cast_le.mpr (gLocal_le_card_divisorSupports hn)
    _ = ∑ _S ∈ divisorSupports n, (1 : ℝ) := by simp
    _ ≤ ∑ S ∈ divisorSupports n, (n : ℝ) ^ s * (totientProduct S : ℝ) ^ (-s) :=
      Finset.sum_le_sum (fun S hS => one_le_rankin_weight hn hS s hs)
    _ = (n : ℝ) ^ s * ∑ S ∈ divisorSupports n, (totientProduct S : ℝ) ^ (-s) :=
      (Finset.mul_sum _ _ _).symm

/-- The real Rankin upper bound, valid even for `s = 0`. -/
theorem gLocal_le_rankin_of_nonneg {n : ℕ} (hn : 0 < n) (s : ℝ) (hs : 0 ≤ s) :
    (gLocal n : ℝ) ≤ (n : ℝ) ^ s *
      ∏ p ∈ candidatePrimes n, (1 + ((p - 1 : ℕ) : ℝ) ^ (-s)) := by
  calc
    (gLocal n : ℝ) ≤ (n : ℝ) ^ s *
        ∑ S ∈ divisorSupports n, (totientProduct S : ℝ) ^ (-s) :=
      gLocal_le_rankin_sum hn s hs
    _ ≤ (n : ℝ) ^ s *
        ∑ S ∈ (candidatePrimes n).powerset, (totientProduct S : ℝ) ^ (-s) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg n) s)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun S _ _ => Real.rpow_nonneg (Nat.cast_nonneg (totientProduct S)) (-s))
    _ = (n : ℝ) ^ s *
        ∏ p ∈ candidatePrimes n, (1 + ((p - 1 : ℕ) : ℝ) ^ (-s)) := by
      rw [sum_support_weights_eq_product]

/-- The requested real Rankin inequality for every positive exponent. -/
theorem gLocal_le_rankin {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    (gLocal n : ℝ) ≤ (n : ℝ) ^ s *
      ∏ p ∈ candidatePrimes n, (1 + ((p - 1 : ℕ) : ℝ) ^ (-s)) :=
  gLocal_le_rankin_of_nonneg hn s hs.le

/-! ## Axiom audit -/


end Erdos821Upper
