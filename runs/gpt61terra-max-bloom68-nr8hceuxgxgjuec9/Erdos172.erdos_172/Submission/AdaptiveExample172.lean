import Submission.AdaptiveColors172

/-! An explicit support-dependent, non-fixed-prime valuation coloring. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace AdaptiveExample172

/-- Exponent parity at the largest prime of a specified support. -/
def topLabel (S : Finset ℕ) (n : ℕ) : Multiplicative (ZMod 2) :=
  if Nat.Prime (S.sup id) then
    Multiplicative.ofAdd (padicValNat (S.sup id) n : ZMod 2)
  else 1

theorem topLabel_one (S : Finset ℕ) : topLabel S 1 = 1 := by
  by_cases h : Nat.Prime (S.sup id)
  · simp [topLabel, h]
  · simp [topLabel, h]

theorem topLabel_mul (S : Finset ℕ) (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    topLabel S (x*y) = topLabel S x * topLabel S y := by
  by_cases h : Nat.Prime (S.sup id)
  · let : Fact (Nat.Prime (S.sup id)) := ⟨h⟩
    apply Multiplicative.toAdd.injective
    simp only [topLabel, if_pos h]
    change (padicValNat (S.sup id) (x*y) : ZMod 2) =
      (padicValNat (S.sup id) x : ZMod 2) + (padicValNat (S.sup id) y : ZMod 2)
    rw [padicValNat.mul hx.ne' hy.ne', Nat.cast_add]
  · simp [topLabel, h]

/-- 0 or 1 according to the parity of the exponent of the largest prime
factor; for 0 and 1 the default is 0. -/
def largestPrimeColor (n : ℕ) : Fin 2 :=
  let z := Multiplicative.toAdd (topLabel n.primeFactors n)
  ⟨z.val, ZMod.val_lt z⟩

theorem largest_prime_exponent_parity (m : ℕ) :
    ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, 0 < x) ∧ ∃ c : Fin 2,
      ∀ T : Finset A, T.Nonempty →
        largestPrimeColor (∑ x ∈ T, (x : ℕ)) = c ∧
        largestPrimeColor (∏ x ∈ T, (x : ℕ)) = c := by
  classical
  let M : Finset ℕ → Type := fun _ => Multiplicative (ZMod 2)
  let psi : ∀ S, ℕ → M S := topLabel
  let F : ∀ S, ℕ → (Empty → ℕ) → M S → Fin 2 := fun _ _ _ z =>
    ⟨(Multiplicative.toAdd z).val, ZMod.val_lt (Multiplicative.toAdd z)⟩
  have hcard : ∀ S, Fintype.card (M S) ≤ 2 := by
    intro S
    simp [M]
  have hone : ∀ S, psi S 1 = 1 := topLabel_one
  have hmul : ∀ S x y, 0 < x → 0 < y → psi S (x*y) = psi S x * psi S y := topLabel_mul
  let p : Empty → ℕ := Empty.elim
  have hp : ∀ j, Nat.Prime (p j) := fun j => Empty.elim j
  obtain ⟨A, hA, hpos, c, hc⟩ :=
    AdaptiveColors172.support_dependent_finite_primes 2 2 m 1 (by omega)
      p hp M hcard psi hone hmul F
  refine ⟨A, hA, (fun x hx => (hpos x hx).1), c, ?_⟩
  intro T hT
  have h := hc T hT
  simpa [AdaptiveColors172.supportDependentColor, largestPrimeColor, psi, F] using h

#print axioms largest_prime_exponent_parity
end AdaptiveExample172
