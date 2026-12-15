import Mathlib

/-!
Finite local matching for congruence-thickened algebraic lines.  These are
exact identities about ideals and additive subgroups; they do not assert a
number-field average or the Erdős 975 asymptotic.
-/

namespace Erdos975LocalMatching975

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

/-- An index-divisible shift cannot change membership in an additive
subgroup.  This also respects mathlib's convention for infinite index. -/
theorem add_nsmul_mem_iff_of_index_dvd (I : AddSubgroup G) (x y : G)
    (Q : ℕ) (hQ : I.index ∣ Q) :
    x + Q • y ∈ I ↔ x ∈ I := by
  obtain ⟨k, rfl⟩ := hQ
  have hy : (I.index * k) • y ∈ I := by
    rw [mul_nsmul]
    exact I.nsmul_mem (I.nsmul_index_mem y) k
  constructor
  · intro h
    have := I.sub_mem h hy
    simpa using this
  · intro h
    exact I.add_mem h hy

/-- A common modulus divisible by every positive integer up to `L`. -/
noncomputable def localModulus (L : ℕ) : ℕ :=
  (Finset.Icc 1 L).lcm id

theorem index_dvd_localModulus (I : AddSubgroup G) (L : ℕ)
    (hpos : 0 < I.index) (hL : I.index ≤ L) : I.index ∣ localModulus L := by
  apply Finset.dvd_lcm
  exact Finset.mem_Icc.mpr ⟨hpos, hL⟩

open Classical in
/-- Simultaneous exact matching of any finite weighted family of subgroup
membership tests whose positive indices are at most `L`. -/
theorem finite_weighted_matching (s : Finset (AddSubgroup G))
    (x y : G) (L : ℕ) (w : AddSubgroup G → ℝ)
    (hindex : ∀ I ∈ s, 0 < I.index ∧ I.index ≤ L) :
    (∑ I ∈ s, if x + localModulus L • y ∈ I then w I else 0) =
      ∑ I ∈ s, if x ∈ I then w I else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro I hI
  have h := hindex I hI
  have hiff := add_nsmul_mem_iff_of_index_dvd I x y (localModulus L)
    (index_dvd_localModulus I L h.1 h.2)
  simp only [hiff]

section Ideals

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]

/-- Ideal-norm version: in the ring of integers, `Ideal.absNorm I` is the
index of the underlying additive subgroup. -/
theorem ideal_add_nsmul_mem_iff_of_norm_dvd (I : Ideal R) (x y : R)
    (Q : ℕ) (hQ : Ideal.absNorm I ∣ Q) :
    x + Q • y ∈ I ↔ x ∈ I := by
  have hindex : I.toAddSubgroup.index ∣ Q := by
    simpa only [Ideal.absNorm_eq_index] using hQ
  exact add_nsmul_mem_iff_of_index_dvd I.toAddSubgroup x y Q hindex

open Classical in
/-- A whole finite family of ideal-divisor tests is matched, exactly and
pointwise, by a shift through the common modulus. -/
theorem finite_weighted_ideal_matching (s : Finset (Ideal R))
    (x y : R) (L : ℕ) (w : Ideal R → ℝ)
    (hnorm : ∀ I ∈ s, 0 < Ideal.absNorm I ∧ Ideal.absNorm I ≤ L) :
    (∑ I ∈ s, if x + localModulus L • y ∈ I then w I else 0) =
      ∑ I ∈ s, if x ∈ I then w I else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro I hI
  have h := hnorm I hI
  have hindex : 0 < I.toAddSubgroup.index ∧ I.toAddSubgroup.index ≤ L := by
    simpa only [Ideal.absNorm_eq_index] using h
  have hiff := add_nsmul_mem_iff_of_index_dvd I.toAddSubgroup x y (localModulus L)
    (index_dvd_localModulus I.toAddSubgroup L hindex.1 hindex.2)
  change (if x + localModulus L • y ∈ I.toAddSubgroup then w I else 0) =
    (if x ∈ I.toAddSubgroup then w I else 0)
  simp only [hiff]

end Ideals

#print axioms add_nsmul_mem_iff_of_index_dvd
#print axioms index_dvd_localModulus
#print axioms finite_weighted_matching
#print axioms ideal_add_nsmul_mem_iff_of_norm_dvd
#print axioms finite_weighted_ideal_matching

end Erdos975LocalMatching975
