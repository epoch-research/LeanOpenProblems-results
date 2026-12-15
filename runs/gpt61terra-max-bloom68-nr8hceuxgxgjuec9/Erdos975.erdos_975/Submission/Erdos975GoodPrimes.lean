import Submission.Erdos975SimpleHensel

/-!
# Good-prime root bounds for arbitrary separable polynomials

The integer resultant of `f` and `f'` is nonzero as soon as the rational
polynomial is separable.  Outside the prime divisors of this integer, every
mod-`p` root is simple.  Combining this with the unique-lift theorem gives
`ρ_f(p^k) = ρ_f(p) ≤ deg f` for all `k ≥ 1`, with a single finite exceptional
set.  In particular this applies to every nonconstant primitive irreducible
integer polynomial.  No estimate at the exceptional primes or root-mean
limit is asserted here.
-/

open Polynomial
namespace Erdos975GoodPrimes

open Erdos975SourceAudit Erdos975SimpleHensel

/-- The integer resultant of the polynomial and its formal derivative. -/
noncomputable def derivativeResultant (f : ℤ[X]) : ℤ :=
  f.resultant f.derivative

/-- Rational separability, a weaker assumption than irreducibility, makes the
integer resultant nonzero. -/
theorem derivativeResultant_ne_zero_of_separable (f : ℤ[X])
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    derivativeResultant f ≠ 0 := by
  have hcop : IsCoprime (f.map (Int.castRingHom ℚ))
      ((f.derivative).map (Int.castRingHom ℚ)) := by
    rw [← Polynomial.derivative_map]
    exact (Polynomial.separable_def _).mp hsep
  have hres := Polynomial.resultant_ne_zero _ _ hcop
  have hmap := Polynomial.resultant_map_map f f.derivative f.natDegree
    f.derivative.natDegree (Int.castRingHom ℚ)
  have hdeg (g : ℤ[X]) : (g.map (Int.castRingHom ℚ)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective g
  have hres' : (f.map (Int.castRingHom ℚ)).resultant
      (f.derivative.map (Int.castRingHom ℚ)) f.natDegree f.derivative.natDegree ≠ 0 := by
    simpa only [hdeg] using hres
  rw [hmap] at hres'
  exact Int.cast_ne_zero.mp hres'

/-- Nonconstant primitive irreducible integer polynomials are rationally
separable, by Gauss's lemma and characteristic zero. -/
theorem rational_separable_of_primitive_irreducible (f : ℤ[X])
    (hprim : f.IsPrimitive) (hirr : Irreducible f) :
    (f.map (Int.castRingHom ℚ)).Separable :=
  ((Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr).separable

/-- If `p` does not divide the derivative resultant, all roots modulo `p`
are simple.  The degree condition rules out a constant polynomial whose
reduction is zero. -/
theorem simple_of_not_dvd_resultant (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (p : ℕ) [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ derivativeResultant f) :
    ∀ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot x →
      (f.derivative.map (Int.castRingHom (ZMod p))).eval x ≠ 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    f f.derivative le_rfl le_rfl (Or.inl hfdeg)
  intro x hx hd
  have heq := congrArg (fun g : ℤ[X] ↦
    (g.map (Int.castRingHom (ZMod p))).eval x) hab
  have hD : ((derivativeResultant f : ℤ) : ZMod p) ≠ 0 := by
    intro hh
    exact hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh)
  have hx' : (f.map (Int.castRingHom (ZMod p))).eval x = 0 := hx
  apply hD
  simpa [Polynomial.map_add, Polynomial.map_mul, hx', hd, derivativeResultant] using heq.symm

/-- At these primes the reduction is a nonzero polynomial. -/
theorem map_ne_zero_of_not_dvd_resultant (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (p : ℕ) [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ derivativeResultant f) :
    f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro hz
  have hx : (f.map (Int.castRingHom (ZMod p))).IsRoot (0 : ZMod p) := by
    simp [hz, Polynomial.IsRoot]
  have hd := simple_of_not_dvd_resultant f hfdeg p hp 0 hx
  rw [← Polynomial.derivative_map, hz] at hd
  simp at hd

/-- Bound the number of roots in a prime field by the degree, even if the
leading coefficient drops, provided the reduction is nonzero. -/
theorem rootCoeff_prime_le_degree (f : ℤ[X]) (p : ℕ) [Fact p.Prime]
    (hmap : f.map (Int.castRingHom (ZMod p)) ≠ 0) :
    polynomialRootCoeff f p ≤ (f.natDegree : ℝ) := by
  classical
  let F := f.map (Int.castRingHom (ZMod p))
  have hF : F ≠ 0 := hmap
  have hc : Nat.card {x : ZMod p // F.IsRoot x} ≤ f.natDegree := by
    calc
      Nat.card {x : ZMod p // F.IsRoot x} = F.roots.toFinset.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1
        ext x
        simp [Polynomial.mem_roots hF]
      _ ≤ F.roots.card := Multiset.toFinset_card_le _
      _ ≤ F.natDegree := Polynomial.card_roots' F
      _ ≤ f.natDegree := Polynomial.natDegree_map_le
  simpa [polynomialRootCoeff, (Fact.out : p.Prime).ne_zero, F] using
    (show (Nat.card {x : ZMod p // F.IsRoot x} : ℝ) ≤ f.natDegree by exact_mod_cast hc)

/-- Uniform, exact good-prime-power root count and degree bound. -/
theorem rootCoeff_good_prime_power (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (p k : ℕ) [Fact p.Prime] (hk : 0 < k)
    (hp : ¬ (p : ℤ) ∣ derivativeResultant f) :
    polynomialRootCoeff f (p ^ k) = polynomialRootCoeff f p ∧
      polynomialRootCoeff f (p ^ k) ≤ (f.natDegree : ℝ) := by
  have hEq := rootCoeff_prime_power_eq_prime_of_simple p k hk f
    (simple_of_not_dvd_resultant f hfdeg p hp)
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact rootCoeff_prime_le_degree f p (map_ne_zero_of_not_dvd_resultant f hfdeg p hp)

/-- Only finitely many primes can fail the good-prime hypothesis. -/
theorem finite_exceptional_primes (f : ℤ[X])
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    {p : ℕ | p.Prime ∧ (p : ℤ) ∣ derivativeResultant f}.Finite := by
  have hD : (derivativeResultant f).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (derivativeResultant_ne_zero_of_separable f hsep)
  apply ((derivativeResultant f).natAbs.divisors.finite_toSet).subset
  intro p hp
  rw [Finset.mem_coe, Nat.mem_divisors]
  exact ⟨Int.natCast_dvd.mp hp.2, hD⟩

/-- Good-prime root-power stability outside a finite set for every
nonconstant primitive irreducible integral polynomial. -/
theorem finite_bad_prime_power_roots (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hprim : f.IsPrimitive) (hirr : Irreducible f) :
    ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S → ∀ k : ℕ, 0 < k →
      polynomialRootCoeff f (p ^ k) = polynomialRootCoeff f p ∧
      polynomialRootCoeff f (p ^ k) ≤ (f.natDegree : ℝ) := by
  classical
  let S := (finite_exceptional_primes f
    (rational_separable_of_primitive_irreducible f hprim hirr)).toFinset
  refine ⟨S, ?_⟩
  intro p hp hpS k hk
  letI : Fact p.Prime := ⟨hp⟩
  have hnot : ¬ (p : ℤ) ∣ derivativeResultant f := by
    intro h
    apply hpS
    exact (finite_exceptional_primes f
      (rational_separable_of_primitive_irreducible f hprim hirr)).mem_toFinset.mpr ⟨hp, h⟩
  exact rootCoeff_good_prime_power f hfdeg p k hk hnot

#print axioms derivativeResultant_ne_zero_of_separable
#print axioms rootCoeff_good_prime_power
#print axioms finite_bad_prime_power_roots

end Erdos975GoodPrimes
