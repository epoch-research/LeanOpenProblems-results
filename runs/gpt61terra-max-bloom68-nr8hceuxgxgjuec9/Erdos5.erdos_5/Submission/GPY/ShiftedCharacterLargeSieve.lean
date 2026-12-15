import Submission.GPY.CharacterLargeSieve

/-!
# Primitive-character large sieve on arbitrary intervals

The coefficient vector may begin at an arbitrary natural offset `M`.  Shifting
an additive frequency multiplies its Fourier sum by a unit-modulus phase, so
it does not change the large-sieve constant.  This is the interval form needed
for Type-I and Type-II estimates in a Vaughan/BV argument.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 1000000

namespace GPY.ShiftedCharacterLargeSieve

open GPY.ExponentialKernel GPY.FareyLargeSieve GPY.GaussNorm
open GPY.PrimitiveCharacter GPY.CharacterLargeSieve

/-- A reusable fixed-modulus consequence of a primitive Gauss transform. -/
theorem energy_le_of_gauss_transform {q : ℕ} [NeZero q]
    (z : ZMod q → ℂ) (S : DirichletCharacter ℂ q → ℂ)
    (htransform : ∀ χ ∈ primitiveSet q,
      (∑ r : ZMod q, χ⁻¹ r * z r) = tau χ⁻¹ * S χ) :
    (q : ℝ) * (∑ χ ∈ primitiveSet q, ‖S χ‖ ^ 2) ≤
      (q.totient : ℝ) * (∑ r : ZMod q, ‖z r‖ ^ 2) := by
  classical
  have hpoint (χ : DirichletCharacter ℂ q) (hχ : χ ∈ primitiveSet q) :
      ‖∑ r : ZMod q, χ⁻¹ r * z r‖ ^ 2 = (q : ℝ) * ‖S χ‖ ^ 2 := by
    have hp := (mem_primitiveSet χ).mp hχ
    rw [htransform χ hχ, norm_mul, mul_pow, norm_tau_sq χ⁻¹ (primitive_inv χ hp)]
  have hsubset : (∑ χ ∈ primitiveSet q, ‖∑ r : ZMod q, χ⁻¹ r * z r‖ ^ 2) ≤
      ∑ χ : DirichletCharacter ℂ q, ‖∑ r : ZMod q, χ⁻¹ r * z r‖ ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro χ hχ hnot
    positivity
  calc
    _ = ∑ χ ∈ primitiveSet q, ‖∑ r : ZMod q, χ⁻¹ r * z r‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun χ hχ => (hpoint χ hχ).symm)
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖∑ r : ZMod q, χ⁻¹ r * z r‖ ^ 2 := hsubset
    _ ≤ _ := character_inv_bessel z

/-- A character sum over the interval `M, …, M + N - 1`. -/
noncomputable def shiftedCharacterSum (q N M : ℕ) (a : Fin N → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n : Fin N, χ ((M + n.val : ℕ) : ZMod q) * a n

noncomputable def shiftedEnergy (q N M : ℕ) (a : Fin N → ℂ) : ℝ :=
  ∑ χ ∈ primitiveSet q, ‖shiftedCharacterSum q N M a χ‖ ^ 2

/-- Shifted additive vector, restricted to reduced residue classes. -/
noncomputable def shiftedReducedVector {q : ℕ} [NeZero q] (N M : ℕ)
    (a : Fin N → ℂ) (r : ZMod q) : ℂ := by
  classical
  exact if IsUnit r then
    ∑ n : Fin N, ZMod.stdAddChar (r * ((M + n.val : ℕ) : ZMod q)) * a n
  else 0

/-- The Gauss transform remains exact for an arbitrary interval offset. -/
theorem shifted_gauss_transform {q N M : ℕ} [NeZero q] (a : Fin N → ℂ)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    (∑ r : ZMod q, χ⁻¹ r * shiftedReducedVector N M a r) =
      tau χ⁻¹ * shiftedCharacterSum q N M a χ := by
  classical
  have hdrop : (∑ r : ZMod q, χ⁻¹ r * shiftedReducedVector N M a r) =
      ∑ r : ZMod q, χ⁻¹ r *
        (∑ n : Fin N, ZMod.stdAddChar (r * ((M + n.val : ℕ) : ZMod q)) * a n) := by
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hu : IsUnit r
    · simp [shiftedReducedVector, hu]
    · simp [shiftedReducedVector, hu, MulChar.map_nonunit _ hu]
  rw [hdrop]
  unfold shiftedCharacterSum
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Finset.sum_mul, primitive_gauss_at χ hχ]
  ring

/-- A shift multiplies each reduced additive sum by one phase. -/
theorem shiftedReducedVector_eq_phase_mul {q : ℕ} [NeZero q] (N M : ℕ)
    (a : Fin N → ℂ) (r : ZMod q) :
    shiftedReducedVector N M a r =
      phase ((r.val : ℝ) / q * M) * reducedVector N a r := by
  classical
  by_cases hu : IsUnit r
  · simp only [shiftedReducedVector, reducedVector, if_pos hu, additiveVector, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [stdAddChar_mul_eq_phase, stdAddChar_mul_eq_phase]
    have heq : (r.val : ℝ) / q * ((M + n.val : ℕ) : ℝ) =
        (r.val : ℝ) / q * M + (r.val : ℝ) / q * n.val := by
      push_cast
      ring
    rw [heq, phase_add]
    ring
  · simp [shiftedReducedVector, reducedVector, hu]

theorem norm_shiftedReducedVector {q : ℕ} [NeZero q] (N M : ℕ)
    (a : Fin N → ℂ) (r : ZMod q) :
    ‖shiftedReducedVector N M a r‖ = ‖reducedVector N a r‖ := by
  rw [shiftedReducedVector_eq_phase_mul, norm_mul, phase_norm, one_mul]

/-- Fixed-modulus primitive-character inequality for a shifted interval. -/
theorem shifted_local {q N M : ℕ} [NeZero q] (a : Fin N → ℂ) :
    (q : ℝ) * shiftedEnergy q N M a ≤
      (q.totient : ℝ) * (∑ r : ZMod q, ‖reducedVector N a r‖ ^ 2) := by
  have h := energy_le_of_gauss_transform (shiftedReducedVector N M a)
    (shiftedCharacterSum q N M a) (fun χ hχ =>
      shifted_gauss_transform a χ ((mem_primitiveSet χ).mp hχ))
  simpa only [shiftedEnergy, norm_shiftedReducedVector] using h

/-- Primitive-character large sieve for arbitrary offsets, with logarithmic
loss and a constant depending on the interval length `N`, not its location. -/
theorem shifted_primitive_character_large_sieve (Q N M : ℕ) (hQ : 0 < Q)
    (a : Fin N → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) * shiftedEnergy q N M a) ≤
      ((N : ℝ) + 4 * ((Q ^ 2 : ℕ) : ℝ) * (1 + Real.log ((Q ^ 2 : ℕ) : ℝ))) *
        (∑ n : Fin N, ‖a n‖ ^ 2) := by
  classical
  let f : ℕ × ℕ → ℝ := fun qa =>
    ‖∑ n : Fin N, phase (frequency qa * n.val) * a n‖ ^ 2
  have hlocal (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
      ((q : ℝ) / (q.totient : ℝ)) * shiftedEnergy q N M a ≤
        ∑ b ∈ (Finset.range q).filter (fun b => b.Coprime q), f (q, b) := by
    have hqpos : 0 < q := by have := (Finset.mem_Icc.mp hq).1; omega
    letI : NeZero q := ⟨hqpos.ne'⟩
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hqpos)
    have hp := shifted_local (q := q) (M := M) a
    rw [reducedVector_energy_eq a] at hp
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hφ).2
    simpa only [f, frequency, mul_comm] using hp
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q,
        ∑ b ∈ (Finset.range q).filter (fun b => b.Coprime q), f (q, b) :=
      Finset.sum_le_sum hlocal
    _ = ∑ qa ∈ farey Q, f qa := (sum_farey_eq Q f).symm
    _ ≤ _ := farey_additive_large_sieve Q N hQ a

#print axioms energy_le_of_gauss_transform
#print axioms shifted_gauss_transform
#print axioms shiftedReducedVector_eq_phase_mul
#print axioms shifted_primitive_character_large_sieve

end GPY.ShiftedCharacterLargeSieve
