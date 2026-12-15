import Submission.GPY.CharacterBessel

/-!
# Primitive characters and additive exponential sums

The Gauss-sum transform converts a primitive character sum into a linear
combination of additive sums at reduced residues.  Together with character
orthogonality and `|τ(χ)|² = q`, this gives the fixed-modulus character large
sieve inequality.  The global Farey summation is handled separately.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 800000

namespace GPY.PrimitiveCharacter

open GPY.GaussNorm GPY.CharacterBessel

/-- The finite set of primitive Dirichlet characters of a given modulus. -/
noncomputable def primitiveSet (q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical
  exact Finset.univ.filter (fun χ => χ.IsPrimitive)

theorem mem_primitiveSet {q : ℕ} (χ : DirichletCharacter ℂ q) :
    χ ∈ primitiveSet q ↔ χ.IsPrimitive := by
  classical
  simp [primitiveSet]

/-- The finite character sum associated to a coefficient vector. -/
noncomputable def characterSum (q N : ℕ) (a : Fin N → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n : Fin N, χ (n.val : ZMod q) * a n

/-- Sum the squared character sums over primitive characters of modulus `q`. -/
noncomputable def primitiveEnergy (q N : ℕ) (a : Fin N → ℂ) : ℝ :=
  ∑ χ ∈ primitiveSet q, ‖characterSum q N a χ‖ ^ 2

/-- The additive sums at all residue classes modulo `q`. -/
noncomputable def additiveVector {q : ℕ} [NeZero q] (N : ℕ) (a : Fin N → ℂ)
    (r : ZMod q) : ℂ :=
  ∑ n : Fin N, ZMod.stdAddChar (r * (n.val : ZMod q)) * a n

/-- The additive vector with non-reduced classes zeroed out. -/
noncomputable def reducedVector {q : ℕ} [NeZero q] (N : ℕ) (a : Fin N → ℂ)
    (r : ZMod q) : ℂ := by
  classical
  exact if IsUnit r then additiveVector N a r else 0

/-- A primitive Gauss sum at an arbitrary multiplier, including nonunits. -/
theorem primitive_gauss_at {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (n : ZMod q) :
    (∑ r : ZMod q, χ⁻¹ r * ZMod.stdAddChar (r * n)) = χ n * tau χ⁻¹ := by
  have h := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar (primitive_inv χ hχ) n
  simpa only [gaussSum, AddChar.mulShift_apply, inv_inv, tau, mul_comm] using h

/-- Exact finite Gauss transform of a primitive character sum. -/
theorem primitive_gauss_transform {q N : ℕ} [NeZero q] (a : Fin N → ℂ)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    (∑ r : ZMod q, χ⁻¹ r * reducedVector N a r) =
      tau χ⁻¹ * characterSum q N a χ := by
  classical
  have hdrop : (∑ r : ZMod q, χ⁻¹ r * reducedVector N a r) =
      ∑ r : ZMod q, χ⁻¹ r * additiveVector N a r := by
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hu : IsUnit r
    · simp [reducedVector, hu]
    · simp [reducedVector, hu, MulChar.map_nonunit _ hu]
  rw [hdrop]
  unfold additiveVector characterSum
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Finset.sum_mul, primitive_gauss_at χ hχ]
  ring

/-- The Bessel bound is unchanged when every character is replaced by its
inverse. -/
theorem character_inv_bessel {q : ℕ} [NeZero q] (z : ZMod q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ r : ZMod q, χ⁻¹ r * z r‖ ^ 2) ≤
      (q.totient : ℝ) * (∑ r : ZMod q, ‖z r‖ ^ 2) := by
  have heq : (∑ χ : DirichletCharacter ℂ q, ‖∑ r : ZMod q, χ⁻¹ r * z r‖ ^ 2) =
      ∑ χ : DirichletCharacter ℂ q, ‖∑ r : ZMod q, χ r * z r‖ ^ 2 := by
    exact Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ q))
      (fun (χ : DirichletCharacter ℂ q) => ‖∑ r : ZMod q, χ r * z r‖ ^ 2)
  rw [heq]
  exact character_bessel z

/-- Fixed-modulus primitive-character large-sieve inequality in a form with
no division: the factor `q` arises exactly from the Gauss norm. -/
theorem primitive_character_local {q N : ℕ} [NeZero q] (a : Fin N → ℂ) :
    (q : ℝ) * primitiveEnergy q N a ≤
      (q.totient : ℝ) * (∑ r : ZMod q, ‖reducedVector N a r‖ ^ 2) := by
  classical
  let z : ZMod q → ℂ := reducedVector N a
  have hpoint (χ : DirichletCharacter ℂ q) (hχ : χ ∈ primitiveSet q) :
      ‖∑ r : ZMod q, χ⁻¹ r * z r‖ ^ 2 =
        (q : ℝ) * ‖characterSum q N a χ‖ ^ 2 := by
    have hp := (mem_primitiveSet χ).mp hχ
    change ‖∑ r : ZMod q, χ⁻¹ r * reducedVector N a r‖ ^ 2 = _
    rw [primitive_gauss_transform a χ hp, norm_mul, mul_pow,
      norm_tau_sq χ⁻¹ (primitive_inv χ hp)]
  have hsubset : (∑ χ ∈ primitiveSet q, ‖∑ r : ZMod q, χ⁻¹ r * z r‖ ^ 2) ≤
      ∑ χ : DirichletCharacter ℂ q, ‖∑ r : ZMod q, χ⁻¹ r * z r‖ ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro χ hχ hnot
    positivity
  have hb := character_inv_bessel z
  calc
    _ = ∑ χ ∈ primitiveSet q, ‖∑ r : ZMod q, χ⁻¹ r * z r‖ ^ 2 := by
      rw [primitiveEnergy, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun χ hχ => (hpoint χ hχ).symm)
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖∑ r : ZMod q, χ⁻¹ r * z r‖ ^ 2 := hsubset
    _ ≤ (q.totient : ℝ) * (∑ r : ZMod q, ‖z r‖ ^ 2) := hb

#print axioms primitive_gauss_at
#print axioms primitive_gauss_transform
#print axioms character_inv_bessel
#print axioms primitive_character_local

end GPY.PrimitiveCharacter
