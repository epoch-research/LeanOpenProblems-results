import Submission.GPY.RootPrime
import Submission.GPY.SingularLower

/-!
# GPY local densities and their singular-series factors

The two multiplicative densities are the exact finite coefficients in the
unweighted and prime-weighted divisor sums.  This file identifies their
prime factors with the local factors of the already-defined singular series.
-/

open Finset
open scoped BigOperators

namespace GPY.RootDensity

open GPY.Detector GPY.DivisorExpansion GPY.RootBounds GPY.RootCRT GPY.RootPrime
open GPY.SingularSubsets

/-- Density of all tuple roots modulo `q`. -/
noncomputable def massDensity (S : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q => ((roots q S).card : ℝ) / (q : ℝ), by simp [roots]⟩

/-- Density of reduced tuple roots among the reduced residue classes. -/
noncomputable def primeDensity (S : Finset ℕ) (h : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q => ((reducedRoots q S h).card : ℝ) / (q.totient : ℝ), by
    simp [reducedRoots, roots]⟩

@[simp] theorem massDensity_apply (S : Finset ℕ) (q : ℕ) :
    massDensity S q = ((roots q S).card : ℝ) / (q : ℝ) := rfl

@[simp] theorem primeDensity_apply (S : Finset ℕ) (h q : ℕ) :
    primeDensity S h q = ((reducedRoots q S h).card : ℝ) / (q.totient : ℝ) := rfl

/-- Multiplicativity of the unweighted root density. -/
theorem massDensity_multiplicative (S : Finset ℕ) : (massDensity S).IsMultiplicative := by
  constructor
  · simp [massDensity, roots]
  · intro m n hcop
    simp only [massDensity_apply, card_roots_mul m n hcop S, Nat.cast_mul,
      mul_div_mul_comm]

/-- Multiplicativity of the prime-weighted reduced-root density. -/
theorem primeDensity_multiplicative (S : Finset ℕ) (h : ℕ) :
    (primeDensity S h).IsMultiplicative := by
  constructor
  · simp [primeDensity, reducedRoots, roots]
  · intro m n hcop
    simp only [primeDensity_apply, card_reducedRoots_mul m n hcop S h,
      Nat.totient_mul hcop, Nat.cast_mul, mul_div_mul_comm]

/-- A translated reduced-root class injects into the reduced residue classes. -/
theorem card_reducedRoots_le_totient (q h : ℕ) (S : Finset ℕ) :
    (reducedRoots q S h).card ≤ q.totient := by
  classical
  by_cases hq : q = 0
  · subst q
    simp [reducedRoots, roots]
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq
  rw [Nat.totient_eq_card_coprime]
  apply Finset.card_le_card_of_injOn (fun a => (a + h) % q)
  · intro a ha
    have har := (Finset.mem_filter.mp ha).1
    have hac := (Finset.mem_filter.mp ha).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hqpos), ?_⟩
    exact ((coprime_mod_iff (a + h) q).2 hac).symm
  · intro a ha b hb hab
    have halt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp ha).1).1
    have hblt : b < q := Finset.mem_range.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hb).1).1
    have hm := (shifted_residue_iff (q := q) (a := b) (n := a) (h := h) hblt).1 hab
    simpa [Nat.mod_eq_of_lt halt] using hm

theorem massDensity_nonneg (S : Finset ℕ) (q : ℕ) : 0 ≤ massDensity S q := by
  simp only [massDensity_apply]
  positivity

theorem primeDensity_nonneg (S : Finset ℕ) (h q : ℕ) : 0 ≤ primeDensity S h q := by
  simp only [primeDensity_apply]
  positivity

theorem massDensity_le_one (S : Finset ℕ) (q : ℕ) : massDensity S q ≤ 1 := by
  by_cases hq : q = 0
  · subst q; simp
  have hp : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  rw [massDensity_apply, div_le_one hp]
  exact_mod_cast card_roots_le q S

theorem primeDensity_le_one (S : Finset ℕ) (h q : ℕ) : primeDensity S h q ≤ 1 := by
  by_cases hq : q = 0
  · subst q; simp
  have hp : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)
  rw [primeDensity_apply, div_le_one hp]
  exact_mod_cast card_reducedRoots_le_totient q h S

/-- At a prime, the unweighted local density is the fraction of occupied
shift classes. -/
theorem massDensity_prime (p : ℕ) (hp : p.Prime) (S : Finset ℕ) :
    massDensity S p = ((setResidues p S).card : ℝ) / (p : ℝ) := by
  rw [massDensity_apply, card_roots_prime_eq_card_setResidues p hp]

/-- At a prime, the reduced local density counts occupied classes of the
augmented tuple other than the distinguished prime-shift class. -/
theorem primeDensity_prime (p : ℕ) (hp : p.Prime) (S : Finset ℕ) (h : ℕ) :
    primeDensity S h p = (((setResidues p (insert h S)).card : ℝ) - 1) / ((p : ℝ) - 1) := by
  have hcard : ((reducedRoots p S h).card : ℝ) + 1 =
      ((setResidues p (insert h S)).card : ℝ) := by
    exact_mod_cast card_reducedRoots_prime_add_one p hp S h
  rw [primeDensity_apply, Nat.totient_prime hp, Nat.cast_sub hp.one_le]
  push_cast
  congr 1
  linarith

/-- The mass-density Euler factor is exactly the unnormalized local
singular-series factor. -/
theorem one_sub_massDensity_prime (p : ℕ) (hp : p.Prime) (S : Finset ℕ) :
    1 - massDensity S p =
      setLocalFactor p S * (1 - 1 / (p : ℝ)) ^ S.card := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb : 1 - 1 / (p : ℝ) ≠ 0 := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hpos : 0 < 1 - 1 / (p : ℝ) := by
      apply sub_pos.mpr
      exact (div_lt_one (by linarith)).2 hp1
    exact ne_of_gt hpos
  rw [massDensity_prime p hp S]
  unfold setLocalFactor
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hb)]
  field_simp

/-- The corresponding reduced-density identity, valid both for inside and
outside shifts.  The extra factor `(1-1/p)` records the conditioning on a
prime residue class. -/
theorem one_sub_primeDensity_prime (p : ℕ) (hp : p.Prime) (S : Finset ℕ) (h : ℕ) :
    (1 - primeDensity S h p) * (1 - 1 / (p : ℝ)) =
      setLocalFactor p (insert h S) *
        (1 - 1 / (p : ℝ)) ^ (insert h S).card := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hb : 1 - 1 / (p : ℝ) ≠ 0 := by
    have hpos : 0 < 1 - 1 / (p : ℝ) := by
      apply sub_pos.mpr
      exact (div_lt_one (by linarith)).2 hp1
    exact ne_of_gt hpos
  rw [primeDensity_prime p hp S h]
  unfold setLocalFactor
  field_simp
  <;> ring

#print axioms massDensity_multiplicative
#print axioms primeDensity_multiplicative
#print axioms card_reducedRoots_le_totient
#print axioms massDensity_le_one
#print axioms primeDensity_le_one
#print axioms massDensity_prime
#print axioms primeDensity_prime
#print axioms one_sub_massDensity_prime
#print axioms one_sub_primeDensity_prime

end GPY.RootDensity
