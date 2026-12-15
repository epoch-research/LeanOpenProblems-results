import Submission.Erdos406PrefixCount
import Mathlib.ModelTheory.Arithmetic.Presburger.Definability
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-!
# Arithmetic-progression obstruction for Erdős 406

This file proves that no three admissible exponents of 4 form a nontrivial
arithmetic progression. It is an unconditional partial result and does not
assert that the entire set of exponents is finite.
-/

namespace Erdos406Progressions

open Erdos406Partial Erdos406PrefixCount

/-- An admissible integer has an admissible digit at every position, including
    positions above its most significant digit. -/
lemma cantor_digit (n i : ℕ) (h : Cantor n) : (n / 3^i) % 3 ≤ 1 :=
  cantor_mod _ (cantor_div_pow n i h)

lemma three_digit_cycle (a u : ℕ) (ha : a < 3) (hu : u % 3 ≠ 0) :
    a = 2 ∨ (a + u)%3 = 2 ∨ (a + 2*u)%3 = 2 := by
  have hu3 := Nat.mod_lt u (by decide : 0 < 3)
  have hu' : u % 3 = 1 ∨ u % 3 = 2 := by omega
  interval_cases a <;> rcases hu' with h | h <;>
    simp [Nat.add_mod, Nat.mul_mod, h]


/-- Any three 4-powers at equally spaced exponents have, at one fixed ternary
    digit, the three different values 0, 1, 2 in some order. -/
theorem digit_obstruction_three_terms (a d : ℕ) (hd : 0 < d) :
    ∃ k : ℕ,
      ((4^a / 3^k) % 3 = 2) ∨
      ((4^(a+d) / 3^k) % 3 = 2) ∨
      ((4^(a+2*d) / 3^k) % 3 = 2) := by
  obtain ⟨k, u, hu, hdu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : d ≠ 0) 3 (by decide)
  have humod : u % 3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hu
  let A := (4^a / 3^(k+1)) % 3
  have hAlt : A < 3 := Nat.mod_lt _ (by decide)
  have hu1 : (4^(a+d) / 3^(k+1)) % 3 = (A+u)%3 := by
    have h := four_next_digit_lift k a u
    have he : a + d = a + u * 3^k := by rw [hdu]; ring
    rw [he]
    exact h
  have hu2 : (4^(a+2*d) / 3^(k+1)) % 3 = (A+2*u)%3 := by
    have h := four_next_digit_lift k a (2*u)
    have he : a + 2*d = a + (2*u) * 3^k := by rw [hdu]; ring
    rw [he]
    exact h
  refine ⟨k+1, ?_⟩
  change A = 2 ∨ _
  rw [hu1, hu2]
  exact three_digit_cycle A u hAlt humod

/-- The exponents of admissible powers of 4 are 3-term-progression-free. -/
theorem no_three_term_progression (a d : ℕ) (hd : 0 < d) :
    ¬ (Cantor (4^a) ∧ Cantor (4^(a+d)) ∧ Cantor (4^(a+2*d))) := by
  rintro ⟨h0, h1, h2⟩
  obtain ⟨k, hbad | hbad | hbad⟩ := digit_obstruction_three_terms a d hd
  · have h := cantor_digit _ k h0; omega
  · have h := cantor_digit _ k h1; omega
  · have h := cantor_digit _ k h2; omega

/-- An infinite arithmetic progression cannot be contained in the solution
    exponents. In fact, a counterexample occurs among its first three terms. -/
theorem no_progression_contained (a d : ℕ) (hd : 0 < d) :
    ¬ ∀ t : ℕ, Cantor (4^(a+t*d)) := by
  intro h
  apply no_three_term_progression a d hd
  exact ⟨by simpa using h 0, by simpa using h 1, h 2⟩

/-- Exponent set corresponding exactly to the original finiteness assertion. -/
def solutionExponents : Set ℕ := {m | Cantor (4^m)}

/-- The solution-exponent set is 3AP-free in mathlib's standard sense. -/
theorem solutionExponents_threeAPFree : ThreeAPFree solutionExponents := by
  rw [threeAPFree_iff_eq_right]
  intro a ha b hb c hc heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hac | hca
  · have hab : a < b := by omega
    let d := b-a
    have hd : 0 < d := by dsimp [d]; omega
    have hb' : b = a+d := by dsimp [d]; omega
    have hc' : c = a+2*d := by dsimp [d]; omega
    apply no_three_term_progression a d hd
    exact ⟨ha, by simpa [solutionExponents, hb'] using hb,
      by simpa [solutionExponents, hc'] using hc⟩
  · have hcb : c < b := by omega
    let d := b-c
    have hd : 0 < d := by dsimp [d]; omega
    have hb' : b = c+d := by dsimp [d]; omega
    have ha' : a = c+2*d := by dsimp [d]; omega
    apply no_three_term_progression c d hd
    exact ⟨hc, by simpa [solutionExponents, hb'] using hb,
      by simpa [solutionExponents, ha'] using ha⟩


/-- Ultimate periodicity cannot hold for an infinite subset of the solution
    exponents, because any periodic tail would contain a three-term progression. -/
theorem ultimately_periodic_iff_finite :
    (∃ k p : ℕ, 0 < p ∧ ∀ x ≥ k,
      x ∈ solutionExponents ↔ x+p ∈ solutionExponents) ↔ solutionExponents.Finite := by
  constructor
  · rintro ⟨k, p, hp, hperiod⟩
    have hn (x : ℕ) (hx : k ≤ x) : x ∉ solutionExponents := by
      intro h0
      have h1 : x+p ∈ solutionExponents := (hperiod x hx).mp h0
      have h2 : x+p+p ∈ solutionExponents :=
        (hperiod (x+p) (by omega)).mp h1
      apply no_three_term_progression x p hp
      have he : x+p+p = x+2*p := by omega
      exact ⟨h0, h1, by simpa [solutionExponents, he] using h2⟩
    apply (Set.finite_lt_nat k).subset
    intro x hx
    change x < k
    by_contra hlt
    exact hn x (by omega) hx
  · intro hf
    obtain ⟨B, hB⟩ := hf.bddAbove
    refine ⟨B+1, 1, by omega, ?_⟩
    intro x hx
    have hn0 : x ∉ solutionExponents := by
      intro h
      have hh := hB h
      omega
    have hn1 : x+1 ∉ solutionExponents := by
      intro h
      have hh := hB h
      omega
    simp [hn0, hn1]

/-- Presburger definability of the exponent set is equivalent to the desired
    finiteness; it is not an independently established premise. -/
theorem presburger_iff_finite (A : Set ℕ) :
    A.Definable₁ FirstOrder.Language.presburger solutionExponents ↔
      solutionExponents.Finite :=
  FirstOrder.Language.presburger.definable₁_iff_ultimately_periodic.trans
    ultimately_periodic_iff_finite

/-- The same equivalence stated using the exact set in Spec.lean. -/
theorem presburger_iff_erdos406 (A : Set ℕ) :
    A.Definable₁ FirstOrder.Language.presburger solutionExponents ↔
      {n : ℕ | n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [0, 1]}.Finite :=
  (presburger_iff_finite A).trans erdos_406_finite_iff_exponents_finite.symm


#print axioms digit_obstruction_three_terms
#print axioms no_three_term_progression
#print axioms no_progression_contained
#print axioms ultimately_periodic_iff_finite
#print axioms presburger_iff_erdos406

end Erdos406Progressions
