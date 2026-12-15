import Submission.OddPrime
import Submission.BinarySix

/-!
# A bound for each fixed prime characteristic

The bound here depends on the characteristic.  It applies to Desarguesian
planes, not arbitrary abstract finite projective planes.
-/

open Configuration
open scoped LinearAlgebra.Projectivization

namespace Erdos1159.FixedCharacteristic

variable (p : ℕ) [Fact p.Prime]
variable (K : Type) [Field K] [Finite K] [CharP K p]

abbrev PG := OddPrime.PG K

/-- The characteristic-dependent intersection bound: 6 in characteristic 2,
`p + 1` in odd characteristic. -/
def bound (p : ℕ) : ℕ := if p = 2 then 6 else p + 1

/-- Every finite field of a fixed prime characteristic has a blocker with a
bound depending only on that characteristic. -/
theorem exists_blocking :
    ∃ S : Set (PG K), ∀ l : PG K,
      1 ≤ (S ∩ {x : PG K | x ∈ l}).ncard ∧
      (S ∩ {x : PG K | x ∈ l}).ncard ≤ bound p := by
  classical
  by_cases hp : p = 2
  · subst p
    simpa [bound] using BinarySix.exists_blocking_six_of_finite K
  · have hprime : p.Prime := Fact.out
    have hp3 : 3 ≤ p := by have := hprime.two_le; omega
    have hodd : Odd p := hprime.odd_iff.mpr hp3
    simpa [bound, hp] using OddPrime.exists_blocking p K hodd

/-- For a fixed prime, the same bound works for all its Galois extensions. -/
theorem galois_uniform :
    ∃ C : ℕ, 1 < C ∧ ∀ h : ℕ,
      ∃ S : Set (PG (GaloisField p h)), ∀ l : PG (GaloisField p h),
        1 ≤ (S ∩ {x : PG (GaloisField p h) | x ∈ l}).ncard ∧
        (S ∩ {x : PG (GaloisField p h) | x ∈ l}).ncard ≤ C := by
  refine ⟨bound p, ?_, ?_⟩
  · have hp : 1 < p := (Fact.out : p.Prime).one_lt
    unfold bound
    split <;> omega
  · intro h
    exact exists_blocking p (GaloisField p h)

end Erdos1159.FixedCharacteristic
