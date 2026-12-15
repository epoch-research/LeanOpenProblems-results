import Submission.AdaptiveMonoid172

/-!
Concrete support-dependent finite-monoid colorings. The finite monoid and
its multiplicative map may vary arbitrarily with the entire prime support,
provided a fixed bound on their cardinalities is given. This is a restricted
coloring class and does not prove the unrestricted Erdős 172 conjecture.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace AdaptiveColors172
universe u v

/-- A color may choose its monoid, multiplicative map and postprocessing
arbitrarily as a function of the number's full prime support. -/
def supportDependentColor {ι : Type u} {r : ℕ}
    (M : Finset ℕ → Type v) (psi : ∀ S, ℕ → M S)
    (F : ∀ S, ℕ → (ι → ℕ) → M S → Fin r)
    (q : ℕ) (p : ι → ℕ) (n : ℕ) : Fin r :=
  F n.primeFactors (n % q) (fun i => padicValNat (p i) n) (psi n.primeFactors n)

/-- The adaptive-support conclusion in the exact `Finset A` form of the
specification, for the support-dependent coloring family above. -/
theorem support_dependent_monoid_color {ι : Type u} (base : ℕ) (hbase : 2 ≤ base)
    (K r m : ℕ) (q : ℕ) (hq : q ∣ base) (p : ι → ℕ)
    (hprime : ∀ j, Nat.Prime (p j)) (hpbase : ∀ j, p j ∣ base)
    (M : Finset ℕ → Type v) [∀ S, CommMonoid (M S)] [∀ S, Fintype (M S)]
    (hcard : ∀ S, Fintype.card (M S) ≤ K)
    (psi : ∀ S, ℕ → M S) (hone : ∀ S, psi S 1 = 1)
    (hmul : ∀ S x y, 0 < x → 0 < y → psi S (x*y) = psi S x * psi S y)
    (F : ∀ S, ℕ → (ι → ℕ) → M S → Fin r) :
    ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x ∧ base ∣ x) ∧ ∃ c : Fin r,
      ∀ T : Finset A, T.Nonempty →
        supportDependentColor M psi F q p (∑ x ∈ T, (x : ℕ)) = c ∧
        supportDependentColor M psi F q p (∏ x ∈ T, (x : ℕ)) = c := by
  classical
  obtain ⟨S, hS⟩ := AdaptiveMonoid172.adaptive_monoid_support_finite.{u,v}
    base hbase K r m
  obtain ⟨k, hk, hSk⟩ := hS (M S) (hcard S) (psi S) (hone S) (hmul S)
  obtain ⟨A, hA, hpos, c, hc⟩ :=
    hSk ι p hprime hpbase q hq (fun t _ v z => F S t v z)
  refine ⟨A, hA, hpos, c, ?_⟩
  intro T hT
  have h := hc T hT
  constructor
  · change F (∑ x ∈ T, (x : ℕ)).primeFactors
      ((∑ x ∈ T, (x : ℕ)) % q)
      (fun i => padicValNat (p i) (∑ x ∈ T, (x : ℕ)))
      (psi (∑ x ∈ T, (x : ℕ)).primeFactors (∑ x ∈ T, (x : ℕ))) = c
    rw [h.1]
    exact h.2.2.2.2.1
  · change F (∏ x ∈ T, (x : ℕ)).primeFactors
      ((∏ x ∈ T, (x : ℕ)) % q)
      (fun i => padicValNat (p i) (∏ x ∈ T, (x : ℕ)))
      (psi (∏ x ∈ T, (x : ℕ)).primeFactors (∏ x ∈ T, (x : ℕ))) = c
    rw [h.2.1]
    exact h.2.2.2.2.2

/-- With a finite controlled prime family and a positive modulus, the
preliminary common base can always be chosen automatically. -/
theorem support_dependent_finite_primes {ι : Type u} [Fintype ι]
    (K r m q : ℕ) (hq : 0 < q) (p : ι → ℕ) (hprime : ∀ j, Nat.Prime (p j))
    (M : Finset ℕ → Type v) [∀ S, CommMonoid (M S)] [∀ S, Fintype (M S)]
    (hcard : ∀ S, Fintype.card (M S) ≤ K)
    (psi : ∀ S, ℕ → M S) (hone : ∀ S, psi S 1 = 1)
    (hmul : ∀ S x y, 0 < x → 0 < y → psi S (x*y) = psi S x * psi S y)
    (F : ∀ S, ℕ → (ι → ℕ) → M S → Fin r) :
    ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x ∧ q ∣ x) ∧ ∃ c : Fin r,
      ∀ T : Finset A, T.Nonempty →
        supportDependentColor M psi F q p (∑ x ∈ T, (x : ℕ)) = c ∧
        supportDependentColor M psi F q p (∏ x ∈ T, (x : ℕ)) = c := by
  classical
  let P : ℕ := ∏ i, p i
  let base : ℕ := 2 * q * P
  have hP : 0 < P := Finset.prod_pos (fun i _ => (hprime i).pos)
  have hqp : 0 < q * P := Nat.mul_pos hq hP
  have hbase : 2 ≤ base := by dsimp [base]; nlinarith
  have hqbase : q ∣ base := dvd_mul_of_dvd_left (dvd_mul_left q 2) P
  have hpbase : ∀ i, p i ∣ base := by
    intro i
    have hd : p i ∣ P := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
    exact dvd_mul_of_dvd_right hd (2 * q)
  obtain ⟨A, hcardA, ha, c, hmono⟩ :=
    support_dependent_monoid_color base hbase K r m q hqbase p hprime hpbase
      M hcard psi hone hmul F
  exact ⟨A, hcardA, fun x hx => ⟨(ha x hx).1, hqbase.trans (ha x hx).2⟩, c, hmono⟩

#print axioms support_dependent_finite_primes
#print axioms supportDependentColor
#print axioms support_dependent_monoid_color
end AdaptiveColors172
