import Submission.Maynard.PresieveLocal
import Submission.Maynard.Admissible

/-!
# Admissible tuples have a reduced pre-sieving class

For any finite admissible set of shifts and any positive modulus `W`, a
single residue class modulo `W` makes every translated shift coprime to
`W`.  The proof chooses an unoccupied residue modulo each prime divisor of
`W` and combines the choices by the verified finite CRT.  The modulus need
not be squarefree.
-/

open Finset
open scoped BigOperators

namespace Maynard.PresieveResidue

open GPY.SelbergBridge GPY.SingularSubsets Maynard.GeneralCRT Maynard.MultiCRT
open Maynard.PresieveLocal

/-- Admissibility supplies a residue not occupied by the shifts modulo any
prime. -/
theorem exists_unoccupied_residue (S : Finset ℕ) (hS : Admissible S)
    {p : ℕ} (hp : p.Prime) :
    ∃ r : ℕ, r < p ∧ r ∉ setResidues p S := by
  have hc : (setResidues p S).card < (Finset.range p).card := by
    simpa using hS p hp
  have hn : ¬ Finset.range p ⊆ setResidues p S := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨r, hr, hn⟩ := Finset.not_subset.mp hn
  exact ⟨r, Finset.mem_range.mp hr, hn⟩

/-- Every admissible finite tuple has a canonical reduced residue class
modulo any positive `W`. -/
theorem exists_reduced_residue_of_admissible (S : Finset ℕ) (hS : Admissible S)
    {W : ℕ} (hW : 0 < W) :
    ∃ v < W, ∀ h ∈ S, Nat.Coprime (v + h) W := by
  classical
  let P := W.primeFactors
  have hp (p : ℕ) (hpP : p ∈ P) : p.Prime := Nat.prime_of_mem_primeFactors hpP
  let r : ℕ → ℕ := fun p =>
    if hpP : p ∈ P then Classical.choose (exists_unoccupied_residue S hS (hp p hpP)) else 0
  have hr (p : ℕ) (hpP : p ∈ P) : r p < p ∧ r p ∉ setResidues p S := by
    simpa only [r, dif_pos hpP] using
      (Classical.choose_spec (exists_unoccupied_residue S hS (hp p hpP)))
  let a : ℕ → ℕ := fun p => shiftSolution p (r p)
  have hcompat : ∀ p ∈ P, ∀ q ∈ P, a p ≡ a q [MOD Nat.gcd p q] := by
    intro p hpP q hqP
    by_cases hpq : p = q
    · subst q
      exact Nat.ModEq.refl (a p)
    · have hc := (Nat.coprime_primes (hp p hpP) (hp q hqP)).2 hpq
      rw [hc.gcd_eq_one]
      exact Nat.modEq_one
  obtain ⟨n, hn⟩ := exists_of_pairwise_compatible P (fun p => p) a
    (fun p hpP => (hp p hpP).ne_zero) hcompat
  have hcop : ∀ h ∈ S, Nat.Coprime (n + h) W := by
    intro h hh
    apply Nat.Coprime.symm
    apply Nat.coprime_of_dvd
    intro p hp' hpW hpn
    have hpP : p ∈ P := Nat.mem_primeFactors.mpr ⟨hp', hpW, hW.ne'⟩
    have hp0 : 0 < p := hp'.pos
    have ha : p ∣ a p + r p := shiftSolution_divides (r p) hp0
    have hmod : n + h ≡ a p + r p [MOD p] :=
      (Nat.modEq_zero_iff_dvd.mpr hpn).trans (Nat.modEq_zero_iff_dvd.mpr ha).symm
    have hhr : h ≡ r p [MOD p] := (hn p hpP).add_left_cancel hmod
    have heq : h % p = r p := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hr p hpP).1] using hhr
    apply (hr p hpP).2
    exact Finset.mem_image.mpr ⟨h, hh, heq⟩
  refine ⟨n % W, Nat.mod_lt _ hW, ?_⟩
  intro h hh
  have hm : n % W + h ≡ n + h [MOD W] := (Nat.mod_modEq n W).add_right h
  exact (coprime_congr hm).2 (hcop h hh)

/-- Coordinate version, suitable for an injective or non-injective tuple. -/
theorem exists_reduced_residue_for_tuple {k : ℕ} (h : Fin k → ℕ)
    (hadm : Admissible (Finset.univ.image h)) {W : ℕ} (hW : 0 < W) :
    ∃ v < W, ∀ i, Nat.Coprime (v + h i) W := by
  classical
  obtain ⟨v, hv, hred⟩ := exists_reduced_residue_of_admissible _ hadm hW
  refine ⟨v, hv, ?_⟩
  intro i
  exact hred (h i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

#print axioms exists_unoccupied_residue
#print axioms exists_reduced_residue_of_admissible
#print axioms exists_reduced_residue_for_tuple

end Maynard.PresieveResidue
