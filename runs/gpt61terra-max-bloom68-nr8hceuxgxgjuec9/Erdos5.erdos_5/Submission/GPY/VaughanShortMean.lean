import Submission.GPY.VaughanFinite

/-!
# Maximal primitive-character means for Vaughan's short pieces

The short von Mangoldt piece and both short Type-I pieces are now bounded
unconditionally after summing over all primitive characters.  The modulus
one contribution is handled separately from the Pólya–Vinogradov range.
-/

open Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

set_option maxHeartbeats 1500000

namespace GPY.VaughanShortMean

open GPY.VaughanIdentity GPY.VaughanCoefficients GPY.VaughanTypeI
open GPY.CharacterConvolution GPY.CharacterFamily GPY.VaughanFinite
open GPY.BilinearLargeSieve GPY.ScaleBounds

/-- Membership records the positive modulus, its upper bound, and
primitivity of the character. -/
theorem mem_family_info (Q : ℕ) (qc : Σ q : ℕ, DirichletCharacter ℂ q)
    (hqc : qc ∈ family Q) :
    1 ≤ qc.1 ∧ qc.1 ≤ Q ∧ qc.2.IsPrimitive := by
  have h := Finset.mem_sigma.mp hqc
  exact ⟨(Finset.mem_Icc.mp h.1).1, (Finset.mem_Icc.mp h.1).2,
    (GPY.PrimitiveCharacter.mem_primitiveSet qc.2).mp h.2⟩

/-- A common Pólya–Vinogradov majorant for all moduli `q ≤ Q ≤ T`. -/
theorem pvBound_le_uniform (q Q T : ℕ) (hqQ : q ≤ Q) (hQT : Q ≤ T) :
    pvBound q ≤ 3 * Real.sqrt (Q : ℝ) * logScale T := by
  have hqT : q ≤ T := hqQ.trans hQT
  have hlog : logScale q ≤ logScale T := logScale_mono hqT
  have hLT := logScale_ge_one T
  have hLq := logScale_ge_one q
  have hsqrt : Real.sqrt (q : ℝ) ≤ Real.sqrt (Q : ℝ) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast hqQ
  have hfactor : 1 + 2 * (1 + Real.log (q : ℝ)) ≤ 3 * logScale T := by
    dsimp [logScale] at hlog hLT hLq ⊢
    linarith
  have hfactor0 : 0 ≤ 1 + 2 * (1 + Real.log (q : ℝ)) := by
    have := Real.log_natCast_nonneg q
    linarith
  have hprod := mul_le_mul hsqrt hfactor hfactor0 (Real.sqrt_nonneg _)
  dsimp [pvBound]
  calc
    _ ≤ Real.sqrt (Q : ℝ) * (3 * logScale T) := hprod
    _ = _ := by ring

/-- Prefixes of the short von Mangoldt coefficient contain at most `U`
terms, each of size at most the common logarithmic scale. -/
theorem term1_prefix_le (q T U y : ℕ) (hyT : y ≤ T) (χ : DirichletCharacter ℂ q) :
    ‖characterSum q y (term1 U) χ‖ ≤ (U : ℝ) * logScale T := by
  let M := min y U
  have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 y :=
    Finset.Icc_subset_Icc_right (min_le_left _ _)
  have htrunc : characterSum q y (term1 U) χ = characterSum q M (term1 U) χ := by
    unfold characterSum
    symm
    apply Finset.sum_subset hsub
    intro d hd hnot
    have hd' := Finset.mem_Icc.mp hd
    have hUd : U < d := by
      by_contra h
      apply hnot
      exact Finset.mem_Icc.mpr ⟨hd'.1, le_min hd'.2 (Nat.le_of_not_gt h)⟩
    simp [term1, cutoff_apply, Nat.not_le_of_gt hUd]
  have hL : 0 ≤ logScale T := (logScale_ge_one T).trans' (by norm_num)
  have h := characterSum_le_length q M (term1 U) χ (logScale T) hL (by
    intro d hd
    rw [abs_of_nonneg (term1_bounds U d).1]
    calc
      _ ≤ Λ d := (term1_bounds U d).2
      _ ≤ Real.log (d : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ logScale T := log_nat_le_logScale ((Finset.mem_Icc.mp (hsub hd)).2.trans hyT))
  rw [htrunc]
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right y U) hL)

/-- Weighted maximal mean of the first Vaughan piece. -/
theorem term1_mean_le (T Q U : ℕ) :
    arithmeticMean T Q (term1 U) ≤ (Q : ℝ) ^ 2 * (U : ℝ) * logScale T := by
  have hpoint (qc : Σ q : ℕ, DirichletCharacter ℂ q) :
      arithmeticMax T qc.1 (term1 U) qc.2 ≤ (U : ℝ) * logScale T := by
    apply arithmeticMax_le
    intro y hy
    exact term1_prefix_le qc.1 T U y hy qc.2
  have hL : 0 ≤ (U : ℝ) * logScale T := by
    have := logScale_ge_one T
    positivity
  unfold arithmeticMean
  calc
    _ ≤ ∑ qc ∈ family Q, weight qc * ((U : ℝ) * logScale T) := by
      exact Finset.sum_le_sum (fun qc hqc =>
        mul_le_mul_of_nonneg_left (hpoint qc) (weight_nonneg qc))
    _ = (∑ qc ∈ family Q, weight qc) * ((U : ℝ) * logScale T) := by rw [Finset.sum_mul]
    _ ≤ (Q : ℝ) ^ 2 * ((U : ℝ) * logScale T) :=
      mul_le_mul_of_nonneg_right (family_weight_le_sq Q) hL
    _ = _ := by ring

/-- Weighted maximal mean of Vaughan's second piece, with modulus one
isolated and all other moduli controlled by Pólya–Vinogradov. -/
theorem term2_mean_le (T Q V : ℕ) (hQT : Q ≤ T) :
    arithmeticMean T Q (term2 V) ≤
      (T : ℝ) * logScale T ^ 2 +
        6 * (V : ℝ) * (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * logScale T ^ 2 := by
  let L := logScale T
  let A : ℝ := (T : ℝ) * L ^ 2
  let B : ℝ := 6 * (V : ℝ) * Real.sqrt (Q : ℝ) * L ^ 2
  have hL : 0 ≤ L := by dsimp [L]; have := logScale_ge_one T; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hone (qc : Σ q : ℕ, DirichletCharacter ℂ q) (hqc : qc ∈ family Q)
      (hq : qc.1 = 1) : arithmeticMax T qc.1 (term2 V) qc.2 ≤ A := by
    apply arithmeticMax_le
    intro y hy
    exact term2_trivial qc.1 T V y hy qc.2
  have hrest (qc : Σ q : ℕ, DirichletCharacter ℂ q) (hqc : qc ∈ family Q)
      (hq : qc.1 ≠ 1) : arithmeticMax T qc.1 (term2 V) qc.2 ≤ B := by
    have hi := mem_family_info Q qc hqc
    have hqgt : 1 < qc.1 := by omega
    letI : NeZero qc.1 := ⟨(show qc.1 ≠ 0 by omega)⟩
    have hpv := pvBound_le_uniform qc.1 Q T hi.2.1 hQT
    have hmul := mul_le_mul_of_nonneg_left hpv
      (show 0 ≤ (V : ℝ) * (2 * logScale T) by positivity)
    apply arithmeticMax_le
    intro y hy
    have h := term2_primitive qc.1 T V y hy qc.2 hi.2.2 hqgt
    calc
      _ ≤ (V : ℝ) * (2 * logScale T * pvBound qc.1) := h
      _ = ((V : ℝ) * (2 * logScale T)) * pvBound qc.1 := by ring
      _ ≤ ((V : ℝ) * (2 * logScale T)) * (3 * Real.sqrt (Q : ℝ) * logScale T) := hmul
      _ = B := by dsimp [B, L]; ring
  have hmean := family_two_bounds Q
    (fun qc => arithmeticMax T qc.1 (term2 V) qc.2) A B hA hB hone hrest
  change arithmeticMean T Q (term2 V) ≤ _ at hmean
  calc
    _ ≤ A + (Q : ℝ) ^ 2 * B := hmean
    _ = _ := by dsimp [A, B, L]; ring

/-- Weighted maximal mean of the short part of Vaughan's third piece. -/
theorem shortTypeI_mean_le (T Q U V : ℕ) (hQT : Q ≤ T) :
    arithmeticMean T Q (shortTypeI U V) ≤
      (T : ℝ) * logScale T ^ 2 +
        3 * (U : ℝ) * (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * logScale T ^ 2 := by
  let L := logScale T
  let A : ℝ := (T : ℝ) * L ^ 2
  let B : ℝ := 3 * (U : ℝ) * Real.sqrt (Q : ℝ) * L ^ 2
  have hL : 0 ≤ L := by dsimp [L]; have := logScale_ge_one T; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hone (qc : Σ q : ℕ, DirichletCharacter ℂ q) (hqc : qc ∈ family Q)
      (hq : qc.1 = 1) : arithmeticMax T qc.1 (shortTypeI U V) qc.2 ≤ A := by
    apply arithmeticMax_le
    intro y hy
    exact shortTypeI_trivial qc.1 T U V y hy qc.2
  have hrest (qc : Σ q : ℕ, DirichletCharacter ℂ q) (hqc : qc ∈ family Q)
      (hq : qc.1 ≠ 1) : arithmeticMax T qc.1 (shortTypeI U V) qc.2 ≤ B := by
    have hi := mem_family_info Q qc hqc
    have hqgt : 1 < qc.1 := by omega
    letI : NeZero qc.1 := ⟨(show qc.1 ≠ 0 by omega)⟩
    have hpv := pvBound_le_uniform qc.1 Q T hi.2.1 hQT
    apply arithmeticMax_le
    intro y hy
    have h := shortTypeI_primitive qc.1 T U V y hy qc.2 hi.2.2 hqgt
    have hmul := mul_le_mul_of_nonneg_left hpv (show 0 ≤ (U : ℝ) * logScale T by positivity)
    calc
      _ ≤ (U : ℝ) * logScale T * pvBound qc.1 := h
      _ ≤ (U : ℝ) * logScale T * (3 * Real.sqrt (Q : ℝ) * logScale T) := hmul
      _ = B := by dsimp [B, L]; ring
  have hmean := family_two_bounds Q
    (fun qc => arithmeticMax T qc.1 (shortTypeI U V) qc.2) A B hA hB hone hrest
  change arithmeticMean T Q (shortTypeI U V) ≤ _ at hmean
  calc
    _ ≤ A + (Q : ℝ) ^ 2 * B := hmean
    _ = _ := by dsimp [A, B, L]; ring

#print axioms pvBound_le_uniform
#print axioms term1_mean_le
#print axioms term2_mean_le
#print axioms shortTypeI_mean_le

end GPY.VaughanShortMean
