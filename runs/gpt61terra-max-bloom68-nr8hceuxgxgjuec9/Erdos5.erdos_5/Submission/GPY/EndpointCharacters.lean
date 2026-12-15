import Submission.GPY.BVStandard
import Submission.GPY.CharacterLargeSieve

/-!
# Character expansion of maximal prime-progression errors

Character orthogonality turns the endpoint `θ` discrepancy in each reduced
residue class into a sum of twisted prime-log discrepancies.  This file gives
the exact finite identity and a bound for the maximal endpoint error.  An
explicit character-mean proposition is then shown to imply the existing
power-level BV input.  That proposition remains unproved: the primitive to
imprimitive reduction, Vaughan mean values, and small-modulus estimates are
not silently assumed.
-/

open Finset Filter
open scoped BigOperators Topology

set_option maxHeartbeats 1000000

namespace GPY.EndpointCharacters

open GPY.Detector GPY.BVEndpoint GPY.BVStandard GPY.ScaleBounds

/-- The prime-log character sum at a natural endpoint. -/
noncomputable def thetaCharacterSum (q y : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 y, (theta n : ℂ) * χ (n : ZMod q)

/-- Subtract `y` from the principal character, and no main term from the
other characters. -/
noncomputable def characterError (q y : ℕ) (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact thetaCharacterSum q y χ - if χ = 1 then (y : ℂ) else 0

/-- Equality of a canonical residue with a natural number, expressed via
natural remainders. -/
theorem cast_eq_iff_mod_eq {q a n : ℕ} [NeZero q] (ha : a < q) :
    (a : ZMod q) = (n : ZMod q) ↔ n % q = a := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, eq_comm] using hv
  · intro h
    apply ZMod.val_injective q
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt ha, h]

/-- Exact character expansion of the progression theta sum, without dividing
by `φ(q)`. -/
theorem character_theta_identity {q a y : ℕ} [NeZero q]
    (ha : a < q) (hc : Nat.Coprime a q) :
    (∑ χ : DirichletCharacter ℂ q,
        χ ((a : ZMod q)⁻¹) * thetaCharacterSum q y χ) =
      (q.totient : ℂ) * (thetaPrefix y q a : ℂ) := by
  classical
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 hc
  unfold thetaCharacterSum thetaPrefix
  rw [Complex.ofReal_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hinner : (∑ χ : DirichletCharacter ℂ q,
      χ ((a : ZMod q)⁻¹) * ((theta n : ℂ) * χ (n : ZMod q))) =
      (theta n : ℂ) * (∑ χ : DirichletCharacter ℂ q,
        χ ((a : ZMod q)⁻¹) * χ (n : ZMod q)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    ring
  rw [hinner, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  by_cases hm : n % q = a
  · have he : (a : ZMod q) = (n : ZMod q) := (cast_eq_iff_mod_eq ha).2 hm
    simp [he, hm, mul_comm]
  · have he : (a : ZMod q) ≠ (n : ZMod q) := fun he => hm ((cast_eq_iff_mod_eq ha).1 he)
    simp [he, hm]

/-- The principal-character subtraction contributes exactly `y`. -/
theorem principal_correction {q a y : ℕ} [NeZero q] (hc : Nat.Coprime a q) :
    (∑ χ : DirichletCharacter ℂ q,
      χ ((a : ZMod q)⁻¹) * (if χ = 1 then (y : ℂ) else 0)) = (y : ℂ) := by
  classical
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 hc
  have hui : IsUnit ((a : ZMod q)⁻¹) := by
    have h := ZMod.isUnit_inv (m := q) (n := (a : ℤ)) (by simpa using hu)
    simpa using h
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    MulChar.one_apply hui, one_mul]

/-- Exact character identity for the centered endpoint discrepancy. -/
theorem endpointError_character_identity {q a y : ℕ} [NeZero q]
    (ha : a < q) (hc : Nat.Coprime a q) :
    (q.totient : ℂ) * (endpointError y q a : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * characterError q y χ := by
  classical
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  unfold characterError
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [character_theta_identity (y := y) ha hc]
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 hc
  have hui : IsUnit ((a : ZMod q)⁻¹) := by
    have hh := ZMod.isUnit_inv (m := q) (n := (a : ℤ)) (by simpa using hu)
    simpa using hh
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    MulChar.one_apply hui, one_mul]
  unfold endpointError
  push_cast
  field_simp

/-- Each reduced progression discrepancy is bounded by the mean over all
character discrepancies at that endpoint. -/
theorem abs_endpointError_le_characters {q a y : ℕ} [NeZero q]
    (ha : a < q) (hc : Nat.Coprime a q) :
    |endpointError y q a| ≤
      (∑ χ : DirichletCharacter ℂ q, ‖characterError q y χ‖) / (q.totient : ℝ) := by
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hnorm : (q.totient : ℝ) * |endpointError y q a| ≤
      ∑ χ : DirichletCharacter ℂ q, ‖characterError q y χ‖ := by
    have h := congrArg (fun z : ℂ => ‖z‖) (endpointError_character_identity (y := y) ha hc)
    rw [norm_mul, norm_natCast, Complex.norm_real, Real.norm_eq_abs] at h
    rw [h]
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q,
          ‖χ ((a : ZMod q)⁻¹) * characterError q y χ‖ := norm_sum_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖characterError q y χ‖ := by
        apply Finset.sum_le_sum
        intro χ hχ
        rw [norm_mul]
        have hh := χ.norm_le_one ((a : ZMod q)⁻¹)
        have h0 := norm_nonneg (characterError q y χ)
        nlinarith
  apply (le_div_iff₀ hφ).2
  nlinarith

/-- Maximum of the norm of a character discrepancy over all natural endpoints
up to `T`. -/
noncomputable def characterMax (T q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  (Finset.Icc 0 T).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
    (fun y => ‖characterError q y χ‖)

theorem characterMax_nonneg (T q : ℕ) (χ : DirichletCharacter ℂ q) :
    0 ≤ characterMax T q χ := by
  have h := Finset.le_sup' (fun y => ‖characterError q y χ‖)
    (show 0 ∈ Finset.Icc 0 T by simp)
  exact (norm_nonneg _).trans h

theorem characterError_le_max {T q y : ℕ} (χ : DirichletCharacter ℂ q) (hy : y ≤ T) :
    ‖characterError q y χ‖ ≤ characterMax T q χ := by
  simpa only [characterMax] using
    (Finset.le_sup' (fun t => ‖characterError q t χ‖)
      (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hy⟩))

/-- Maximal endpoint discrepancy is controlled by maximal character errors. -/
theorem endpointMax_le_characterMax (T q : ℕ) (hq : 0 < q) :
    endpointMax T q ≤
      (∑ χ : DirichletCharacter ℂ q, characterMax T q χ) / (q.totient : ℝ) := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  have hsum0 : 0 ≤ (∑ χ : DirichletCharacter ℂ q, characterMax T q χ) / (q.totient : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun χ hχ => characterMax_nonneg T q χ)) (Nat.cast_nonneg _)
  unfold endpointMax
  apply Finset.sup'_le
  intro ya hya
  rcases Finset.mem_insert.mp hya with hzero | hbox
  · subst ya
    simp [reducedEndpointError, endpointError, thetaPrefix]
    exact hsum0
  · have hbox' := Finset.mem_product.mp hbox
    have hy : ya.1 ≤ T := (Finset.mem_Icc.mp hbox'.1).2
    have ha : ya.2 < q := Finset.mem_range.mp hbox'.2
    by_cases hc : Nat.Coprime ya.2 q
    · rw [reducedEndpointError, if_pos hc]
      apply (abs_endpointError_le_characters ha hc).trans
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum (fun χ hχ => characterError_le_max χ hy)
    · simpa [reducedEndpointError, hc] using hsum0

/-- Summing the preceding pointwise inequality gives the precise finite
character-mean reduction needed by BV. -/
theorem endpointSum_le_characterMean (T Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, endpointMax T q) ≤
      ∑ q ∈ Finset.Icc 1 Q,
        (∑ χ : DirichletCharacter ℂ q, characterMax T q χ) / (q.totient : ℝ) := by
  apply Finset.sum_le_sum
  intro q hq
  exact endpointMax_le_characterMax T q (by have := (Finset.mem_Icc.mp hq).1; omega)

/-- **Unproved character-mean proposition** sufficient for the power-level
maximal BV statement.  It concerns prime-log character sums, not arbitrary
coefficients; the large-sieve theorem alone does not prove it. -/
def PowerLevelCharacterMean : Prop :=
  ∀ (α : ℝ), 0 < α → α < 1 / 2 → ∀ B : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
      (∑ q ∈ Finset.Icc 1 ⌊(T : ℝ) ^ α⌋₊,
        (∑ χ : DirichletCharacter ℂ q, characterMax T q χ) / (q.totient : ℝ)) ≤
          C * (T : ℝ) / logScale T ^ B

/-- A character-mean estimate implies the concrete maximal BV proposition. -/
theorem powerBV_of_characterMean (hmean : PowerLevelCharacterMean) : PowerLevelEndpointBV := by
  intro α hα hα' B
  obtain ⟨C, hC, hbound⟩ := hmean α hα hα' B
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with T hT
  exact (endpointSum_le_characterMean T _).trans hT

#print axioms character_theta_identity
#print axioms principal_correction
#print axioms endpointError_character_identity
#print axioms abs_endpointError_le_characters
#print axioms endpointMax_le_characterMax
#print axioms endpointSum_le_characterMean
#print axioms powerBV_of_characterMean

end GPY.EndpointCharacters
