import FormalConjecturesUtil

/-!
# Prime avoidance and residue covers

This interface identifies the uniform coprime-interval bound with avoidance of
one arbitrary integer residue for each prime in a finite set. It uses the
coprime-interval predicate explicitly, without importing the problem statement.
-/

namespace Erdos970.Aux

/-- Every interval of length `m` avoids any prescribed residue for each of at
most `k` distinct primes. -/
def PrimeAvoidanceBound (k m : ℕ) : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ k →
    ∀ r : ℕ → ℤ, ∀ a : ℤ, ∃ i : ℕ, i < m ∧
      ∀ p ∈ P, ¬ (p : ℤ) ∣ a + (i : ℤ) - r p

/-- Every point of the interval starting at `a` of length `L` lies in one of
the residue classes prescribed by `r` for the members of `P`. -/
def PrimeResidueCover (P : Finset ℕ) (r : ℕ → ℤ) (a : ℤ) (L : ℕ) : Prop :=
  ∀ i : ℕ, i < L → ∃ p ∈ P, (p : ℤ) ∣ a + (i : ℤ) - r p

/-- Simultaneously realize arbitrary integer residues modulo distinct primes. -/
theorem exists_int_residue_of_primes (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (r : ℕ → ℤ) :
    ∃ b : ℤ, ∀ p ∈ P, (p : ℤ) ∣ b - r p := by
  let c := Nat.chineseRemainderOfFinset
    (fun p => (r p % (p : ℤ)).toNat) (fun p => p) P
    (fun p hp => (hP p hp).ne_zero)
    (by
      intro p hp q hq hpq
      exact (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)
  refine ⟨(c.val : ℤ), ?_⟩
  intro p hp
  have hmod : Int.ModEq (p : ℤ) (c.val : ℤ)
      (((r p % (p : ℤ)).toNat : ℕ) : ℤ) :=
    Int.natCast_modEq_iff.mpr (c.property p hp)
  rw [Int.toNat_of_nonneg
    (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (hP p hp).ne_zero))] at hmod
  exact (hmod.trans (Int.mod_modEq (r p) (p : ℤ))).symm.dvd

/-- The explicit uniform Jacobsthal-bound predicate is equivalent to avoiding
arbitrary prime residues. The forward implication uses the Chinese remainder
theorem; the reverse implication uses zero residues at the prime factors. -/
theorem isJacobsthalBound_iff_primeAvoidanceBound (k m : ℕ) :
    (∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n) ↔
      PrimeAvoidanceBound k m := by
  constructor
  · intro h P hP hcard r a
    let n : ℕ := ∏ p ∈ P, p
    have hn : 0 < n := Finset.prod_pos (fun p hp => (hP p hp).pos)
    have hfac : n.primeFactors = P := Nat.primeFactors_prod hP
    obtain ⟨b, hb⟩ := exists_int_residue_of_primes P hP r
    obtain ⟨i, hi, hcop⟩ := h n hn (by simpa only [hfac] using hcard) (a - b)
    refine ⟨i, hi, ?_⟩
    intro p hp hdiv
    have hpdiv : (p : ℤ) ∣ a - b + (i : ℤ) := by
      have heq : (a + (i : ℤ) - r p) - (b - r p) = a - b + (i : ℤ) := by ring
      simpa only [heq] using dvd_sub hdiv (hb p hp)
    have hpn : p ∣ n := Finset.dvd_prod_of_mem (fun q => q) hp
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hP p hp, Int.natCast_dvd.mp hpdiv, hpn⟩) hcop
  · intro h n hn hcard a
    obtain ⟨i, hi, hav⟩ := h n.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) hcard (fun _ => 0) a
    refine ⟨i, hi, ?_⟩
    by_contra hcop
    obtain ⟨p, hp, hpi, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    apply hav p (hp.mem_primeFactors hpn (Nat.ne_of_gt hn))
    simpa only [sub_zero] using Int.natCast_dvd.mpr hpi

/-- Failure of a residue cover means that some point avoids every residue. -/
theorem not_primeResidueCover_iff (P : Finset ℕ) (r : ℕ → ℤ) (a : ℤ) (L : ℕ) :
    ¬ PrimeResidueCover P r a L ↔
      ∃ i : ℕ, i < L ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ a + (i : ℤ) - r p := by
  classical
  simp only [PrimeResidueCover, not_forall, not_exists, not_and, exists_prop]

/-- A uniform avoidance bound is exactly the absence of an admissible residue
cover of the same length. -/
theorem primeAvoidanceBound_iff_no_cover (k m : ℕ) :
    PrimeAvoidanceBound k m ↔
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ k →
        ∀ r : ℕ → ℤ, ∀ a : ℤ, ¬ PrimeResidueCover P r a m := by
  simp only [PrimeAvoidanceBound, not_primeResidueCover_iff]

/-- An admissible prime residue cover is precisely an obstruction to a uniform
avoidance bound. -/
theorem not_primeAvoidanceBound_iff_exists_cover (k m : ℕ) :
    ¬ PrimeAvoidanceBound k m ↔
      ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ P.card ≤ k ∧
        ∃ r : ℕ → ℤ, ∃ a : ℤ, PrimeResidueCover P r a m := by
  classical
  rw [primeAvoidanceBound_iff_no_cover]
  simp only [not_forall, not_not, exists_prop]

end Erdos970.Aux
