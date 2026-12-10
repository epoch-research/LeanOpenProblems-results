import Submission.FiniteCertificate

/-!
# Clearing denominators in a finite distance certificate

A finite real-coordinate configuration with rational (signed) square roots of
its squared distances can be scaled by a positive natural number to have integer
distances. Nonzero collinearity and circle determinants survive this scaling.
No rationality assumption on the coordinates is required.
-/

open EuclideanGeometry Erdos213.FiniteCertificate

namespace Erdos213.RationalCertificate

/-- The product of the denominators clears a finite family of rationals. -/
theorem common_denominator {ι : Type*} [Fintype ι] (r : ι → ℚ) :
    ∃ L : ℕ, 0 < L ∧ ∀ i, ∃ m : ℤ, (L : ℚ) * r i = (m : ℚ) := by
  classical
  refine ⟨∏ i, (r i).den, Finset.prod_pos (fun i _ => (r i).den_pos), ?_⟩
  intro i
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (r i).den) (Finset.mem_univ i)
  refine ⟨(k : ℤ) * (r i).num, ?_⟩
  rw [hk]
  push_cast
  calc
    (r i).den * (k : ℚ) * r i = (k : ℚ) * ((r i).den * r i) := by ring
    _ = (k : ℚ) * (r i).num := by rw [Rat.den_mul_eq_num]

/-- Squared distances are homogeneous of degree two. -/
theorem squaredDist_smul (L : ℝ) (a b : ℝ²) :
    squaredDist (L • a : ℝ²) (L • b : ℝ²) = L ^ 2 * squaredDist a b := by
  simp only [squaredDist, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The collinearity determinant is homogeneous of degree two. -/
theorem det3_smul (L : ℝ) (a b c : ℝ²) :
    det3 (L • a : ℝ²) (L • b : ℝ²) (L • c : ℝ²) = L ^ 2 * det3 a b c := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The circle determinant is homogeneous of degree four. -/
theorem det4_smul (L : ℝ) (a b c d : ℝ²) :
    det4 (L • a : ℝ²) (L • b : ℝ²) (L • c : ℝ²) (L • d : ℝ²) = L ^ 4 * det4 a b c d := by
  simp only [det4, det3, squaredNorm, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Clear the distance denominators, preserving cardinality and general position.
The natural-number scale is strictly positive, including for an empty configuration. -/
theorem exists_scaled_integer_certificate {n : ℕ} (p : Fin n → ℝ²)
    (hp : Function.Injective p)
    (h3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det3 (p i) (p j) (p k) ≠ 0)
    (h4 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      det4 (p i) (p j) (p k) (p l) ≠ 0)
    (hsq : ∀ i j, i ≠ j → ∃ r : ℚ, squaredDist (p i) (p j) = (r : ℝ) ^ 2) :
    ∃ L : ℕ, 0 < L ∧
      (Set.range (fun i => (L : ℝ) • p i)).Finite ∧
      (Set.range (fun i => (L : ℝ) • p i)).ncard = n ∧
      NonTrilinear (Set.range (fun i => (L : ℝ) • p i)) ∧
      (∀ Q : Set ℝ², Q ⊆ Set.range (fun i => (L : ℝ) • p i) ∧ Q.ncard = 4 →
        ¬ Cospherical Q) ∧
      (Set.range (fun i => (L : ℝ) • p i)).Pairwise
        (fun a b => dist a b ∈ Set.range Int.cast) := by
  classical
  have hsq' : ∀ ij : Fin n × Fin n,
      ∃ r : ℚ, squaredDist (p ij.1) (p ij.2) = (r : ℝ) ^ 2 := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · subst j
      exact ⟨0, by simp [squaredDist]⟩
    · exact hsq i j hij
  choose r hr using hsq'
  obtain ⟨L, hL, hclear⟩ := common_denominator r
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  refine ⟨L, hL, ?_⟩
  apply finite_certificate_of_squared_distances (fun i => (L : ℝ) • p i)
    ((smul_right_injective ℝ² hL0).comp hp)
  · intro i j k hij hik hjk
    rw [det3_smul]
    exact mul_ne_zero (pow_ne_zero 2 hL0) (h3 i j k hij hik hjk)
  · intro i j k l hij hik hil hjk hjl hkl
    rw [det4_smul]
    exact mul_ne_zero (pow_ne_zero 4 hL0) (h4 i j k l hij hik hil hjk hjl hkl)
  · intro i j _
    obtain ⟨m, hm⟩ := hclear (i, j)
    have hm' : (L : ℝ) * (r (i, j) : ℝ) = (m : ℝ) := by exact_mod_cast hm
    refine ⟨m, ?_⟩
    rw [squaredDist_smul, hr (i, j), ← mul_pow, hm']

/-- A real-coordinate, rational-square-distance certificate yields a finite
integer-distance set after scaling. Its conclusion is the conjunction in `Erdos213For`. -/
theorem finite_certificate_of_rational_squared_distances {n : ℕ} (p : Fin n → ℝ²)
    (hp : Function.Injective p)
    (h3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det3 (p i) (p j) (p k) ≠ 0)
    (h4 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      det4 (p i) (p j) (p k) (p l) ≠ 0)
    (hsq : ∀ i j, i ≠ j → ∃ r : ℚ, squaredDist (p i) (p j) = (r : ℝ) ^ 2) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun a b => dist a b ∈ Set.range Int.cast) := by
  obtain ⟨L, _, h⟩ := exists_scaled_integer_certificate p hp h3 h4 hsq
  exact ⟨Set.range (fun i => (L : ℝ) • p i), h⟩

end Erdos213.RationalCertificate
