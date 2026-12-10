import Submission.CommonTarget

/-!
# Lower bounds for the size of the common target

For a finite set `P` of odd primes, write `A = totientProduct P` and
`N = commonTarget P = φ(rad(A)) * A`. We prove `(P.card + 1)! ≤ A ≤ N`.
In fact, the factorial bound only uses that the distinct members of `P`
are natural numbers at least `3`.

Consequently, for every positive real `ε`, all sufficiently large `P.card`
satisfy `(2 : ℝ) ^ P.card ≤ (N : ℝ) ^ ε`, uniformly in `P`.
This bounds only the explicit certificate `2 ^ P.card` from the subset
construction when that construction's hypotheses hold. It is NOT an upper
bound on the full inverse-totient count, which may have additional elements.
No antichain hypothesis is used in any of the size bounds in this module.
-/

set_option autoImplicit false

namespace Erdos821TargetSize

open Erdos821Finite Erdos821CommonTarget
open scoped BigOperators

/-- Distinct natural numbers at least `3` give a factorial lower bound for
`∏ p ∈ P, (p - 1)`. Primality is not needed. -/
theorem factorial_card_add_one_le_totientProduct_of_three_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, 3 ≤ p) :
    (P.card + 1).factorial ≤ totientProduct P := by
  induction P using Finset.induction_on_max with
  | empty => simp [totientProduct]
  | @insert p P hmax ih =>
    have hp : p ∉ P := fun hp => (lt_irrefl p) (hmax p hp)
    have hp3 : 3 ≤ p := hP p (Finset.mem_insert_self p P)
    have hsub : ∀ q ∈ P, 3 ≤ q :=
      fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcard : P.card ≤ p - 3 := by
      calc
        P.card ≤ (Finset.Ico 3 p).card := Finset.card_le_card (by
          intro q hq
          exact Finset.mem_Ico.mpr ⟨hsub q hq, hmax q hq⟩)
        _ = p - 3 := Nat.card_Ico 3 p
    rw [Finset.card_insert_of_notMem hp, Nat.factorial_succ,
      totientProduct, Finset.prod_insert hp]
    exact Nat.mul_le_mul (by omega) (ih hsub)

/-- The factorial lower bound for a finite set of odd primes. -/
theorem factorial_card_add_one_le_totientProduct (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) :
    (P.card + 1).factorial ≤ totientProduct P :=
  factorial_card_add_one_le_totientProduct_of_three_le P (fun p hp => (hP p hp).2)

/-- The radical is positive, so its totient is at least one. Thus `A ≤ N`,
even without assumptions on `P`. -/
theorem totientProduct_le_commonTarget (P : Finset ℕ) :
    totientProduct P ≤ commonTarget P := by
  unfold commonTarget
  exact Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr
    (primeProduct_pos _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)))

/-- The common target of any finite set of odd primes is at least
`(P.card + 1)!`, including for the empty set. -/
theorem factorial_card_add_one_le_commonTarget (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) :
    (P.card + 1).factorial ≤ commonTarget P :=
  (factorial_card_add_one_le_totientProduct P hP).trans
    (totientProduct_le_commonTarget P)

/-- Every positive real power of `n!` eventually dominates `2 ^ n`. -/
theorem exists_two_pow_le_factorial_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → (2 : ℝ) ^ n ≤ (n.factorial : ℝ) ^ ε := by
  have hevent : ∀ᶠ n : ℕ in Filter.atTop,
      ((2 : ℝ) ^ ε⁻¹) ^ n < (n.factorial : ℝ) := by
    simpa using
      (FloorSemiring.eventually_mul_pow_lt_factorial_sub (1 : ℝ) ((2 : ℝ) ^ ε⁻¹) 0)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨K, fun n hn => ?_⟩
  calc
    (2 : ℝ) ^ n = (((2 : ℝ) ^ ε⁻¹) ^ ε) ^ n := by
      rw [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 2) hε.ne']
    _ = (((2 : ℝ) ^ ε⁻¹) ^ n) ^ ε :=
      Real.rpow_pow_comm (Real.rpow_nonneg (by norm_num) _) ε n
    _ ≤ (n.factorial : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) (hK n hn).le hε.le

/-- Uniform limitation of the explicit `2 ^ P.card` certificate: for each
positive `ε`, it is eventually at most the `ε`-th power of its common target.
This is only a bound on the certificate, not an upper bound on the actual
inverse-totient count. No antichain assumption is required. -/
theorem certificate_le_commonTarget_rpow :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 3 ≤ p) → K ≤ P.card →
        (2 : ℝ) ^ P.card ≤ (commonTarget P : ℝ) ^ ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_two_pow_le_factorial_rpow ε hε
  refine ⟨K, fun P hP hcard => ?_⟩
  calc
    (2 : ℝ) ^ P.card ≤ (P.card.factorial : ℝ) ^ ε := hK P.card hcard
    _ ≤ (commonTarget P : ℝ) ^ ε := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hε.le
      exact_mod_cast (Nat.factorial_le (Nat.le_succ P.card)).trans
        (factorial_card_add_one_le_commonTarget P hP)

end Erdos821TargetSize
