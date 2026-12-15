import Submission.CrossFiber1057

/-!
# Large common divisors of prime predecessors: finite checks

This file does not import `Submission.Spec`.  It checks the private-edge
cover reduction, the exact rational-exponent common-multiplier inequality,
and an ordinary Carmichael number whose exponent is small and whose prime
predecessors have no pairwise overlap as large as `(p*r)^(2/5)`.  The
analytic counting theorems in the accompanying research note are not
formalized here.
-/

open Finset
open scoped BigOperators

namespace PairOverlap1057

/-- Every finite cover has an irredundant subcover. Each member of such a
    subcover has a vertex not covered by any other member. For a 2-uniform
    edge cover, this is the finite step behind the spanning star forest. -/
theorem exists_private_subcover {α : Type*} [DecidableEq α]
    (V : Finset α) (E : Finset (Finset α))
    (hcover : ∀ x ∈ V, ∃ e ∈ E, x ∈ e) :
    ∃ F ⊆ E, (∀ x ∈ V, ∃ e ∈ F, x ∈ e) ∧
      ∀ e ∈ F, ∃ x ∈ V, x ∈ e ∧ ∀ f ∈ F, f ≠ e → x ∉ f := by
  classical
  let covers : Finset (Finset (Finset α)) :=
    E.powerset.filter (fun F ↦ ∀ x ∈ V, ∃ e ∈ F, x ∈ e)
  have hnonempty : covers.Nonempty := by
    refine ⟨E, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, hcover⟩
  obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image covers (fun F ↦ F.card) hnonempty
  have hF' := Finset.mem_filter.mp hF
  have hsub : F ⊆ E := Finset.mem_powerset.mp hF'.1
  have hFcover : ∀ x ∈ V, ∃ e ∈ F, x ∈ e := hF'.2
  refine ⟨F, hsub, hFcover, ?_⟩
  intro e he
  by_contra hn
  have halt : ∀ x ∈ V, x ∈ e → ∃ f ∈ F, f ≠ e ∧ x ∈ f := by
    intro x hx hxe
    by_contra h
    have hunique : ∀ f ∈ F, f ≠ e → x ∉ f := by
      intro f hf hfe hxf
      exact h ⟨f, hf, hfe, hxf⟩
    exact hn ⟨x, hx, hxe, hunique⟩
  have herasecover : ∀ x ∈ V, ∃ f ∈ F.erase e, x ∈ f := by
    intro x hx
    obtain ⟨f, hf, hxf⟩ := hFcover x hx
    by_cases hfe : f = e
    · subst f
      obtain ⟨g, hg, hge, hxg⟩ := halt x hx hxf
      exact ⟨g, Finset.mem_erase.mpr ⟨hge, hg⟩, hxg⟩
    · exact ⟨f, Finset.mem_erase.mpr ⟨hfe, hf⟩, hxf⟩
  have herase : F.erase e ∈ covers := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr ((Finset.erase_subset e F).trans hsub), herasecover⟩
  have hle := hmin (F.erase e) herase
  have hlt := Finset.card_erase_lt_of_mem he
  omega

/-- An irredundant edge cover cannot contain an edge whose two endpoints
    both lie in other edges. This finite fact makes every connected component
    of a 2-uniform irredundant cover a star. -/
theorem private_edges_no_middle {α : Type*} [DecidableEq α]
    (F : Finset (Finset α))
    (hprivate : ∀ e ∈ F, ∃ x ∈ e, ∀ f ∈ F, f ≠ e → x ∉ f)
    {a b c d : α}
    (hab : ({a, b} : Finset α) ∈ F) (hbc : ({b, c} : Finset α) ∈ F)
    (hcd : ({c, d} : Finset α) ∈ F)
    (hne1 : ({a, b} : Finset α) ≠ {b, c})
    (hne2 : ({c, d} : Finset α) ≠ {b, c}) : False := by
  obtain ⟨x, hx, hunique⟩ := hprivate {b, c} hbc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hx | hx
  · have hmem : x ∈ ({a, b} : Finset α) := by simp [hx]
    exact (hunique {a, b} hab hne1) hmem
  · have hmem : x ∈ ({c, d} : Finset α) := by simp [hx]
    exact (hunique {c, d} hcd hne2) hmem

/-- With exponent `a/(2a+c)`, a heavy pair with common multiplier `k`
forces a large gcd of its cofactor labels. This is the algebraic step in
(13l); it does not assume that the labels are prime. -/
theorem common_multiplier_heavy_rational (k d₁ d₂ a c : ℕ) (ha : 0 < a)
    (hheavy : ((k*d₁).gcd (k*d₂)) ^ (2*a+c) ≥ ((k*d₁+1)*(k*d₂+1))^a) :
    (d₁*d₂)^a < k^c * (d₁.gcd d₂)^(2*a+c) := by
  rw [Nat.gcd_mul_left] at hheavy
  have hsmall : (k*d₁)*(k*d₂) < (k*d₁+1)*(k*d₂+1) := by
    nlinarith [Nat.zero_le (k*d₁), Nat.zero_le (k*d₂)]
  have hpow : ((k*d₁)*(k*d₂))^a < (k*(d₁.gcd d₂))^(2*a+c) :=
    (Nat.pow_lt_pow_left hsmall (Nat.ne_of_gt ha)).trans_le hheavy
  have hcancel : k^(2*a)*(d₁*d₂)^a < k^(2*a)*(k^c*(d₁.gcd d₂)^(2*a+c)) := by
    calc
      k^(2*a)*(d₁*d₂)^a = ((k*d₁)*(k*d₂))^a := by
        calc
          k^(2*a)*(d₁*d₂)^a = (k^2)^a*(d₁*d₂)^a := by rw [pow_mul]
          _ = ((k^2)*(d₁*d₂))^a := (mul_pow (k^2) (d₁*d₂) a).symm
          _ = ((k*d₁)*(k*d₂))^a := by congr 1; ring
      _ < (k*(d₁.gcd d₂))^(2*a+c) := hpow
      _ = k^(2*a)*(k^c*(d₁.gcd d₂)^(2*a+c)) := by
        rw [mul_pow, pow_add]
        ring
  exact Nat.lt_of_mul_lt_mul_left hcancel

/-- The `2/5` specialization used for the numerical example. -/
theorem common_multiplier_heavy_two_fifths (k d₁ d₂ : ℕ)
    (hheavy : ((k*d₁).gcd (k*d₂)) ^ 5 ≥ ((k*d₁+1)*(k*d₂+1))^2) :
    (d₁*d₂)^2 < k * (d₁.gcd d₂)^5 := by
  simpa only [Nat.reduceMul, Nat.reduceAdd, pow_one] using
    common_multiplier_heavy_rational k d₁ d₂ 2 1 (by norm_num) hheavy

/-- The explicitly checked set of prime factors. -/
def exampleLabels : Finset ℕ := {11, 13, 17, 31, 241}

theorem example_labels_prime : ∀ p ∈ exampleLabels, p.Prime := by
  norm_num [exampleLabels]

theorem example_prime_factors : (18162001 : ℕ).primeFactors = exampleLabels := by
  have hprod : ∏ p ∈ exampleLabels, p = 18162001 := by norm_num [exampleLabels]
  have h := Nat.primeFactors_prod example_labels_prime
  rwa [hprod] at h

theorem example_lambda : ArithmeticFunction.carmichael 18162001 = 240 := by
  have hmul : (11 * 13 * 17 * 31 * 241 : ℕ) = 18162001 := by norm_num
  have hlam : ArithmeticFunction.carmichael (11 * 13 * 17 * 31 * 241 : ℕ) = 240 := by
    rw [ArithmeticFunction.carmichael_mul
        (by norm_num : (11 * 13 * 17 * 31).Coprime 241),
      ArithmeticFunction.carmichael_mul (by norm_num : (11 * 13 * 17).Coprime 31),
      ArithmeticFunction.carmichael_mul (by norm_num : (11 * 13).Coprime 17),
      ArithmeticFunction.carmichael_mul (by norm_num : (11 : ℕ).Coprime 13),
      CrossFiber1057.lambda_prime (by norm_num : Nat.Prime 11),
      CrossFiber1057.lambda_prime (by norm_num : Nat.Prime 13),
      CrossFiber1057.lambda_prime (by norm_num : Nat.Prime 17),
      CrossFiber1057.lambda_prime (by norm_num : Nat.Prime 31),
      CrossFiber1057.lambda_prime (by norm_num : Nat.Prime 241)]
    norm_num
  exact hmul ▸ hlam

theorem example_is_carmichael : IsCarmichael 18162001 := by
  have hmul : (11 * 13 * 17 * 31 * 241 : ℕ) = 18162001 := by norm_num
  have hc : ¬ Nat.Prime (11 * 13 * 17 * 31 * 241 : ℕ) :=
    Nat.not_prime_mul (by norm_num) (by norm_num)
  apply (CrossFiber1057.carmichael_iff_lambda _).mpr
  refine ⟨by norm_num, hmul ▸ hc, ?_⟩
  rw [example_lambda]
  norm_num

/-- The fifth-power comparison expresses the no-heavy-edge condition
    with threshold exponent exactly 2/5, without real approximations. -/
theorem example_has_no_heavy_pair :
    ∀ p ∈ exampleLabels, ∀ r ∈ exampleLabels, p ≠ r →
      (Nat.gcd (p - 1) (r - 1)) ^ 5 < (p * r) ^ 2 := by
  intro p hp r hr hne
  simp only [exampleLabels, Finset.mem_insert, Finset.mem_singleton] at hp hr
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num at *

/-- A genuine ordinary Carmichael number with lambda below the cube-root
    scale and no 2/5-heavy pair of shifted prime factors. -/
theorem actual_low_lambda_no_heavy_pair :
    IsCarmichael 18162001 ∧
    (ArithmeticFunction.carmichael 18162001) ^ 3 < 18162001 ∧
    ∀ p ∈ (18162001 : ℕ).primeFactors,
      ∀ r ∈ (18162001 : ℕ).primeFactors, p ≠ r →
        (Nat.gcd (p - 1) (r - 1)) ^ 5 < (p * r) ^ 2 := by
  refine ⟨example_is_carmichael, ?_, ?_⟩
  · rw [example_lambda]
    norm_num
  · simpa only [example_prime_factors] using example_has_no_heavy_pair


def agpToyLabels : Finset ℕ := {3931, 5503, 8647}

theorem agp_toy_labels_prime : ∀ p ∈ agpToyLabels, p.Prime := by
  norm_num [agpToyLabels]

theorem agp_toy_prime_factors : (187054437571 : ℕ).primeFactors = agpToyLabels := by
  have hprod : ∏ p ∈ agpToyLabels, p = 187054437571 := by norm_num [agpToyLabels]
  have h := Nat.primeFactors_prod agp_toy_labels_prime
  rwa [hprod] at h

theorem agp_toy_lambda : ArithmeticFunction.carmichael 187054437571 = 302610 := by
  have hmul : (3931 * 5503 * 8647 : ℕ) = 187054437571 := by norm_num
  have hlam : ArithmeticFunction.carmichael (3931 * 5503 * 8647 : ℕ) = 302610 := by
    rw [ArithmeticFunction.carmichael_mul (by norm_num : (3931 * 5503).Coprime 8647),
      ArithmeticFunction.carmichael_mul (by norm_num : (3931 : ℕ).Coprime 5503),
      CrossFiber1057.lambda_prime (by norm_num : Nat.Prime 3931),
      CrossFiber1057.lambda_prime (by norm_num : Nat.Prime 5503),
      CrossFiber1057.lambda_prime (by norm_num : Nat.Prime 8647)]
    norm_num
  exact hmul ▸ hlam

theorem agp_toy_is_carmichael : IsCarmichael 187054437571 := by
  have hmul : (3931 * 5503 * 8647 : ℕ) = 187054437571 := by norm_num
  have hc : ¬ Nat.Prime (3931 * 5503 * 8647 : ℕ) :=
    Nat.not_prime_mul (by norm_num) (by norm_num)
  apply (CrossFiber1057.carmichael_iff_lambda _).mpr
  refine ⟨by norm_num, hmul ▸ hc, ?_⟩
  rw [agp_toy_lambda]
  norm_num

theorem agp_toy_no_heavy_pair :
    ∀ p ∈ agpToyLabels, ∀ r ∈ agpToyLabels, p ≠ r →
      (Nat.gcd (p - 1) (r - 1)) ^ 5 < (p * r) ^ 2 := by
  intro p hp r hr hne
  simp only [agpToyLabels, Finset.mem_insert, Finset.mem_singleton] at hp hr
  rcases hp with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl <;> norm_num at *

/-- Every factor in the toy has the common prime 131 in its predecessor,
    larger than the `(2/5)` power of that factor. -/
theorem agp_toy_rough_shift :
    Nat.Prime 131 ∧ ∀ p ∈ (187054437571 : ℕ).primeFactors,
      131 ∣ p - 1 ∧ p ^ 2 < (131 : ℕ) ^ 5 := by
  refine ⟨by norm_num, ?_⟩
  intro p hp
  rw [agp_toy_prime_factors] at hp
  simp only [agpToyLabels, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num


/-- A finite AGP-style toy with one multiplier, squarefree three-label
    cofactors, an exact group identity, and no 2/5-heavy pair. -/
theorem agp_toy_identity_no_heavy :
    Nat.Coprime 131 2310 ∧
    Nat.Prime 3931 ∧ Nat.Prime 5503 ∧ Nat.Prime 8647 ∧
    Nat.Coprime 3931 2310 ∧ Nat.Coprime 5503 2310 ∧ Nat.Coprime 8647 2310 ∧
    3931 = 131 * (2*3*5) + 1 ∧
    5503 = 131 * (2*3*7) + 1 ∧
    8647 = 131 * (2*3*11) + 1 ∧
    (187054437571 : ℕ) % 2310 = 1 ∧
    IsCarmichael 187054437571 ∧
    ArithmeticFunction.carmichael 187054437571 = 131*2310 ∧
    (ArithmeticFunction.carmichael 187054437571)^2 < 187054437571 ∧
    ∀ p ∈ (187054437571 : ℕ).primeFactors,
      ∀ r ∈ (187054437571 : ℕ).primeFactors, p ≠ r →
        (Nat.gcd (p - 1) (r - 1)) ^ 5 < (p * r) ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    agp_toy_is_carmichael, ?_, ?_, ?_⟩
  · norm_num [agp_toy_lambda]
  · rw [agp_toy_lambda]; norm_num
  · simpa only [agp_toy_prime_factors] using agp_toy_no_heavy_pair

/-- A second, explicitly non-Carmichael, six-prime obstruction. -/
def localLabels : Finset ℕ := {67, 73, 181, 281, 617, 2311}

theorem local_labels_prime : ∀ p ∈ localLabels, p.Prime := by
  norm_num [localLabels]

theorem local_prime_factors : (354705291315937 : ℕ).primeFactors = localLabels := by
  have hprod : ∏ p ∈ localLabels, p = 354705291315937 := by norm_num [localLabels]
  have h := Nat.primeFactors_prod local_labels_prime
  rwa [hprod] at h

theorem local_squarefree : Squarefree 354705291315937 := by
  have hprod : ∏ p ∈ localLabels, p = 354705291315937 := by norm_num [localLabels]
  rw [← hprod]
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hne
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (local_labels_prime p hp) (local_labels_prime q hq)).mpr hne
  · intro p hp
    exact (local_labels_prime p hp).squarefree

theorem local_lambda : ArithmeticFunction.carmichael 354705291315937 = 27720 := by
  have hmul : (67 * 73 * 181 * 281 * 617 * 2311 : ℕ) = 354705291315937 := by norm_num
  have hlam : ArithmeticFunction.carmichael (67 * 73 * 181 * 281 * 617 * 2311 : ℕ) =
      27720 := by
    rw [ArithmeticFunction.carmichael_mul
        (by norm_num : (67 * 73 * 181 * 281 * 617).Coprime 2311),
      ArithmeticFunction.carmichael_mul (by norm_num : (67 * 73 * 181 * 281).Coprime 617),
      ArithmeticFunction.carmichael_mul (by norm_num : (67 * 73 * 181).Coprime 281),
      ArithmeticFunction.carmichael_mul (by norm_num : (67 * 73).Coprime 181),
      ArithmeticFunction.carmichael_mul (by norm_num : (67 : ℕ).Coprime 73),
      CrossFiber1057.lambda_prime (by norm_num : Nat.Prime 67),
      CrossFiber1057.lambda_prime (by norm_num : Nat.Prime 73),
      CrossFiber1057.lambda_prime (by norm_num : Nat.Prime 181),
      CrossFiber1057.lambda_prime (by norm_num : Nat.Prime 281),
      CrossFiber1057.lambda_prime (by norm_num : Nat.Prime 617),
      CrossFiber1057.lambda_prime (by norm_num : Nat.Prime 2311)]
    norm_num
  exact hmul ▸ hlam

theorem local_not_carmichael : ¬ IsCarmichael 354705291315937 := by
  intro h
  have hd := ((CrossFiber1057.carmichael_iff_lambda _).mp h).2.2
  rw [local_lambda] at hd
  norm_num at hd

theorem local_no_heavy_pair :
    ∀ p ∈ localLabels, ∀ r ∈ localLabels, p ≠ r →
      (Nat.gcd (p - 1) (r - 1)) ^ 5 < (p * r) ^ 2 := by
  intro p hp r hr hne
  simp only [localLabels, Finset.mem_insert, Finset.mem_singleton] at hp hr
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at *

/-- Factors whose predecessor is not divisible by the given test modulus. -/
def localOmissions (m : ℕ) : Finset ℕ :=
  localLabels.filter (fun p ↦ ¬ m ∣ p - 1)

/-- The non-Carmichael six-prime example passes the no-singleton test for
    every modulus, not merely for finitely many prime powers. -/
theorem local_all_omission_tests (m : ℕ) : (localOmissions m).card ≠ 1 := by
  intro hc
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
  have hpin : p ∈ localLabels := by
    have h : p ∈ localOmissions m := by rw [hp]; simp
    exact (Finset.mem_filter.mp h).1
  have hpnot : ¬ m ∣ p - 1 := by
    have h : p ∈ localOmissions m := by rw [hp]; simp
    exact (Finset.mem_filter.mp h).2
  have hpasses (q : ℕ) (hq : q ∈ localLabels) (hne : q ≠ p) : m ∣ q - 1 := by
    by_contra hd
    have hqmem : q ∈ localOmissions m := Finset.mem_filter.mpr ⟨hq, hd⟩
    rw [hp] at hqmem
    exact hne (Finset.mem_singleton.mp hqmem)
  simp only [localLabels, Finset.mem_insert, Finset.mem_singleton] at hpin
  rcases hpin with rfl | rfl | rfl | rfl | rfl | rfl
  · have ha := hpasses 73 (by simp [localLabels]) (by norm_num)
    have hb := hpasses 281 (by simp [localLabels]) (by norm_num)
    have hd := hpasses 2311 (by simp [localLabels]) (by norm_num)
    have h2 : m ∣ 2 := by
      have h := Nat.dvd_gcd ha (Nat.dvd_gcd hb hd)
      norm_num at h
      exact h
    exact hpnot (h2.trans (by norm_num))
  · have ha := hpasses 67 (by simp [localLabels]) (by norm_num)
    have hb := hpasses 281 (by simp [localLabels]) (by norm_num)
    have h2 : m ∣ 2 := by
      have h := Nat.dvd_gcd ha hb
      norm_num at h
      exact h
    exact hpnot (h2.trans (by norm_num))
  · have ha := hpasses 67 (by simp [localLabels]) (by norm_num)
    have hb := hpasses 281 (by simp [localLabels]) (by norm_num)
    have h2 : m ∣ 2 := by
      have h := Nat.dvd_gcd ha hb
      norm_num at h
      exact h
    exact hpnot (h2.trans (by norm_num))
  · have ha := hpasses 67 (by simp [localLabels]) (by norm_num)
    have hb := hpasses 73 (by simp [localLabels]) (by norm_num)
    have hd := hpasses 617 (by simp [localLabels]) (by norm_num)
    have h2 : m ∣ 2 := by
      have h := Nat.dvd_gcd ha (Nat.dvd_gcd hb hd)
      norm_num at h
      exact h
    exact hpnot (h2.trans (by norm_num))
  · have ha := hpasses 67 (by simp [localLabels]) (by norm_num)
    have hb := hpasses 281 (by simp [localLabels]) (by norm_num)
    have h2 : m ∣ 2 := by
      have h := Nat.dvd_gcd ha hb
      norm_num at h
      exact h
    exact hpnot (h2.trans (by norm_num))
  · have ha := hpasses 67 (by simp [localLabels]) (by norm_num)
    have hb := hpasses 281 (by simp [localLabels]) (by norm_num)
    have h2 : m ∣ 2 := by
      have h := Nat.dvd_gcd ha hb
      norm_num at h
      exact h
    exact hpnot (h2.trans (by norm_num))

/-- The same integer is squarefree, coprime to its small lambda, satisfies
    all omission tests and both full 2- and 3-primary congruences, yet fails
    Korselt modulo 5 and has no heavy predecessor pair. -/
theorem concrete_low_overlap_obstruction :
    ¬ IsCarmichael 354705291315937 ∧
    Squarefree 354705291315937 ∧
    ArithmeticFunction.carmichael 354705291315937 = 27720 ∧
    Nat.Coprime 354705291315937 27720 ∧
    (27720 : ℕ) ^ 3 < 354705291315937 ∧
    8 ∣ 354705291315937 - 1 ∧
    9 ∣ 354705291315937 - 1 ∧
    5 ∣ 27720 ∧ ¬ 5 ∣ 354705291315937 - 1 ∧
    (∀ m : ℕ, (localOmissions m).card ≠ 1) ∧
    ∀ p ∈ (354705291315937 : ℕ).primeFactors,
      ∀ r ∈ (354705291315937 : ℕ).primeFactors, p ≠ r →
        (Nat.gcd (p - 1) (r - 1)) ^ 5 < (p * r) ^ 2 := by
  refine ⟨local_not_carmichael, local_squarefree, local_lambda, ?_, ?_, ?_, ?_, ?_, ?_,
    local_all_omission_tests, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simpa only [local_prime_factors] using local_no_heavy_pair

#print axioms exists_private_subcover
#print axioms private_edges_no_middle
#print axioms common_multiplier_heavy_rational
#print axioms common_multiplier_heavy_two_fifths
#print axioms example_prime_factors
#print axioms example_lambda
#print axioms example_is_carmichael
#print axioms example_has_no_heavy_pair
#print axioms actual_low_lambda_no_heavy_pair
#print axioms agp_toy_identity_no_heavy
#print axioms agp_toy_rough_shift
#print axioms local_all_omission_tests
#print axioms concrete_low_overlap_obstruction

end PairOverlap1057
