import FormalConjecturesUtil

/-!
# Finite certificates for inverse-totient fiber constructions

These are partial results for Erdős Problem 1003. They do **not** prove or
refute infinitely many consecutive equal-totient pairs. The accompanying
ordinary proof reduces one restricted semiprime construction to the finite
bound proved below. The unbounded construction is not formalized here.
-/

namespace Erdos1003.FiberCertificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A weak primality test, used because it is sufficient for the finite bound. -/
def Good (n : ℕ) : Prop :=
  (n = 3 ∨ ¬ 3 ∣ n) ∧ (n = 5 ∨ ¬ 5 ∣ n) ∧ (n = 7 ∨ ¬ 7 ∣ n)

instance (n : ℕ) : Decidable (Good n) := by unfold Good; infer_instance

/-- The relaxation of the factor-pair count, using just trial divisors 3,5,7. -/
def coarseCandidates (s : ℕ) : Finset ℕ :=
  (Finset.range 34).filter (fun a => 0 < a ∧ a*a < s ∧ s % a = 0 ∧
    Good (2*a+1) ∧ Good (2*(s/a)+1))

/-- One element `a` corresponds to a factorization `s=a*b`, `a<b`,
with the two associated numbers `2a+1,2b+1` prime. -/
def semiprimeCandidates (s : ℕ) : Finset ℕ :=
  (Finset.range 34).filter (fun a => 0 < a ∧ a*a < s ∧ s % a = 0 ∧
    Nat.Prime (2*a+1) ∧ Nat.Prime (2*(s/a)+1))

theorem prime_good {n : ℕ} (h : Nat.Prime n) : Good n := by
  unfold Good
  constructor
  · by_cases hd : 3 ∣ n
    · rcases h.eq_one_or_self_of_dvd 3 hd with hc | hc
      · omega
      · exact Or.inl hc.symm
    · exact Or.inr hd
  constructor
  · by_cases hd : 5 ∣ n
    · rcases h.eq_one_or_self_of_dvd 5 hd with hc | hc
      · omega
      · exact Or.inl hc.symm
    · exact Or.inr hd
  · by_cases hd : 7 ∣ n
    · rcases h.eq_one_or_self_of_dvd 7 hd with hc | hc
      · omega
      · exact Or.inl hc.symm
    · exact Or.inr hd

theorem semiprime_le_coarse (s : ℕ) :
    (semiprimeCandidates s).card ≤ (coarseCandidates s).card := by
  apply Finset.card_le_card
  intro a ha
  simp only [semiprimeCandidates, Finset.mem_filter] at ha
  simp only [coarseCandidates, Finset.mem_filter]
  exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1,
    prime_good ha.2.2.2.2.1, prime_good ha.2.2.2.2.2⟩

/-- The only machine enumeration: all 578 odd integers from 1 through 1155.
It uses no primality decision procedure and is proved by kernel reduction. -/
theorem coarse_bound : ∀ j : Fin 578,
    (coarseCandidates (2*j.val+1)).card ≤ 5 := by decide

/-- For odd `s ≤ 1155`, at most five factor pairs can yield two primes.
Since `34^2 > 1155`, the search range includes every `a<b` with `ab=s`. -/
theorem short_odd_semiprime_fiber_bound {s : ℕ} (hs : s ≤ 1155) (ho : Odd s) :
    (semiprimeCandidates s).card ≤ 5 := by
  obtain ⟨j, hj⟩ := ho
  have hjb : j < 578 := by omega
  rw [hj]
  exact (semiprime_le_coarse (2*j+1)).trans (coarse_bound ⟨j,hjb⟩)

/-- Six distinct prime-pair parameters cannot occur in the bounded range. -/
theorem no_six_prime_parameters {s : ℕ} (hs : s ≤ 1155) (ho : Odd s)
    (A : Finset ℕ) (hcard : 6 ≤ A.card)
    (hvalid : ∀ a ∈ A, 0 < a ∧ a*a < s ∧ s % a = 0 ∧
      Nat.Prime (2*a+1) ∧ Nat.Prime (2*(s/a)+1)) : False := by
  have hsub : A ⊆ semiprimeCandidates s := by
    intro a ha
    have hv := hvalid a ha
    have ha34 : a < 34 := by nlinarith [hv.2.1]
    simp only [semiprimeCandidates, Finset.mem_filter, Finset.mem_range]
    exact ⟨ha34, hv⟩
  have hc := Finset.card_le_card hsub
  have hb := short_odd_semiprime_fiber_bound hs ho
  omega

/-- Matching totient entries of a determinant-one matrix do give a collision
provided the factors within both determinant products are coprime. -/
theorem determinant_one_fiber_product {a b c d t : ℕ}
    (ha : Nat.totient a = t) (hb : Nat.totient b = t)
    (hc : Nat.totient c = t) (hd : Nat.totient d = t)
    (had : a.Coprime d) (hbc : b.Coprime c)
    (hdet : a*d+1 = b*c) :
    Nat.totient (a*d) = Nat.totient (a*d+1) := by
  rw [hdet, Nat.totient_mul had, Nat.totient_mul hbc, ha, hb, hc, hd]

/-- A triple of entries in the same totient fiber. -/
theorem triple_fiber_5187 :
    Nat.totient 5186 = 2592 ∧ Nat.totient 5187 = 2592 ∧
      Nat.totient 5188 = 2592 := by
  have h1 : Nat.totient 5186 = 2592 := by
    rw [show 5186 = 2 * 2593 by norm_num,
      Nat.totient_mul (by norm_num : (2:ℕ).Coprime 2593),
      Nat.totient_two, Nat.totient_prime (by norm_num : Nat.Prime 2593)]
  have h2 : Nat.totient 5187 = 2592 := by
    rw [show 5187 = 21 * 247 by norm_num,
      Nat.totient_mul (by norm_num : (21:ℕ).Coprime 247),
      show 21 = 3 * 7 by norm_num,
      show 247 = 13 * 19 by norm_num,
      Nat.totient_mul (by norm_num : (3:ℕ).Coprime 7),
      Nat.totient_mul (by norm_num : (13:ℕ).Coprime 19),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 7),
      Nat.totient_prime (by norm_num : Nat.Prime 13),
      Nat.totient_prime (by norm_num : Nat.Prime 19)]
  have h3 : Nat.totient 5188 = 2592 := by
    rw [show 5188 = 4 * 1297 by norm_num,
      Nat.totient_mul (by norm_num : (4:ℕ).Coprime 1297),
      Nat.totient_prime (by norm_num : Nat.Prime 1297)]
    have h4 : Nat.totient 4 = 2 := by decide
    norm_num [h4]
  exact ⟨h1, h2, h3⟩

/-- The determinant-one identity behind the triple-fiber example. -/
theorem triple_matrix_det : (5186 : ℕ) * 5188 + 1 = 5187^2 := by norm_num

/-- Exact inequality behind the larger-prime cutoff at 79. -/
theorem semiprime_cutoff_arithmetic :
    77 * 79^3 < 2 * 40 * 78^3 := by norm_num

/-- The explicitly enumerated first 76 primes `3 mod 4` starting at 7. -/
def first76 : List ℕ :=
  [7,11,19,23,31,43,47,59,67,71,79,83,103,107,127,131,139,151,163,167,
   179,191,199,211,223,227,239,251,263,271,283,307,311,331,347,359,367,379,
   383,419,431,439,443,463,467,479,487,491,499,503,523,547,563,571,587,599,
   607,619,631,643,647,659,683,691,719,727,739,743,751,787,811,823,827,839,
   859,863]

/-- Exact Euler-product inequality. This checks the listed integers; the
completeness and primality of the list are separately checked in the report. -/
theorem first76_product_gt_half :
    first76.prod < 2 * (first76.map (fun p => p - 1)).prod := by decide

end Erdos1003.FiberCertificates

#print axioms Erdos1003.FiberCertificates.short_odd_semiprime_fiber_bound
#print axioms Erdos1003.FiberCertificates.no_six_prime_parameters
#print axioms Erdos1003.FiberCertificates.determinant_one_fiber_product
#print axioms Erdos1003.FiberCertificates.triple_fiber_5187
#print axioms Erdos1003.FiberCertificates.triple_matrix_det
#print axioms Erdos1003.FiberCertificates.semiprime_cutoff_arithmetic
#print axioms Erdos1003.FiberCertificates.first76_product_gt_half
