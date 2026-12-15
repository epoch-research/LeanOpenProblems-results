import Submission.Bounds
import Submission.OddPrime

/-!
# Sharp bound for characteristic three

The odd-characteristic Frobenius construction gives bound four in every
Desarguesian projective plane over a finite field of characteristic three.
For planes of order at least five, the incidence bound shows this is optimal.
-/

open Configuration
open scoped LinearAlgebra.Projectivization

namespace Erdos1159.CharThree

variable (K : Type) [Field K] [Fintype K] [CharP K 3]

abbrev PG := OddPrime.PG K

/-- The explicit two-graph point set from the odd-prime construction. -/
noncomputable def blockingSet (g : K) : Set (PG K) := OddPrime.blockingSet 3 K g

/-- A nonsquare coefficient makes the two cubic graphs block with cap four. -/
theorem blocking_four (g : K) (hg : ¬ IsSquare g) :
    ∀ l : PG K,
      1 ≤ (blockingSet K g ∩ {x : PG K | x ∈ l}).ncard ∧
      (blockingSet K g ∩ {x : PG K | x ∈ l}).ncard ≤ 4 := by
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  simpa [blockingSet] using OddPrime.blocking 3 K (by decide) g hg

/-- Every finite field of characteristic three admits the construction. -/
theorem exists_blocking_four :
    ∃ S : Set (PG K), ∀ l : PG K,
      1 ≤ (S ∩ {x : PG K | x ∈ l}).ncard ∧
      (S ∩ {x : PG K | x ∈ l}).ncard ≤ 4 := by
  simpa using OddPrime.exists_blocking_of_odd_prime 3 (by norm_num) (by decide) K

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- The same bound is uniform in the Galois extension degree. -/
theorem galois_blocking_four (h : ℕ) :
    letI : Fintype (GaloisField 3 h) := Fintype.ofFinite _
    ∃ S : Set (PG (GaloisField 3 h)), ∀ l : PG (GaloisField 3 h),
      1 ≤ (S ∩ {x : PG (GaloisField 3 h) | x ∈ l}).ncard ∧
      (S ∩ {x : PG (GaloisField 3 h) | x ∈ l}).ncard ≤ 4 := by
  letI : Fintype (GaloisField 3 h) := Fintype.ofFinite _
  exact exists_blocking_four _

open scoped Classical in
/-- The order of the classical plane is the cardinality of its field. -/
theorem field_plane_order : ProjectivePlane.order (PG K) (PG K) = Nat.card K := by
  classical
  letI : Fintype (PG K) := Fintype.ofFinite _
  have hcard := Projectivization.card_of_finrank K (Fin 3 → K)
    (n := 3) (Module.finrank_fin_fun K)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.zero_add, pow_zero, pow_one] at hcard
  have hplane := ProjectivePlane.card_points (PG K) (PG K)
  rw [← Nat.card_eq_fintype_card] at hplane
  nlinarith

/-- For characteristic three and field cardinality at least five, four is optimal. -/
theorem optimum_four (hK : 5 ≤ Nat.card K) :
    (∃ S : Set (PG K), ∀ l : PG K,
      1 ≤ (S ∩ {x : PG K | x ∈ l}).ncard ∧
      (S ∩ {x : PG K | x ∈ l}).ncard ≤ 4) ∧
    ¬ (∃ S : Set (PG K), ∀ l : PG K,
      1 ≤ (S ∩ {x : PG K | x ∈ l}).ncard ∧
      (S ∩ {x : PG K | x ∈ l}).ncard ≤ 3) := by
  classical
  letI : Fintype (PG K) := Fintype.ofFinite _
  refine ⟨exists_blocking_four K, ?_⟩
  apply Erdos1159.Bounds.no_three_blocking_if_order_ge_five
  rw [field_plane_order K]
  exact hK

end Erdos1159.CharThree
