import Submission.GPY.EndpointSW

/-!
# The two analytic parts of small-conductor Siegel–Walfisz

The single-endpoint character-sum estimate is equivalent to the conjunction
of (i) a quantitative prime number theorem for `ψ`, and (ii) the uniform
nonprincipal primitive-character estimate for polylogarithmic conductors.
Both are explicit propositions.  Quantitative PNT is proved in
`ZetaContourControl`; the nonprincipal bound is proved later in
`UnconditionalDistribution`.  This makes clear why ordinary qualitative nonvanishing of Dirichlet
L-functions by itself does not complete the Bombieri–Vinogradov proof.
-/

open Finset Filter Real
open scoped BigOperators Topology ArithmeticFunction

set_option maxHeartbeats 2000000

namespace GPY.SWComponents

open GPY.ScaleBounds GPY.EndpointSW GPY.PrimitiveCharacter
open GPY.PrimePowersCharacters GPY.VaughanReduction

/-- Quantitative PNT proposition, at every fixed logarithmic saving. -/
def QuantitativePNT : Prop :=
  ∀ B : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
    |Chebyshev.psi (T : ℝ) - (T : ℝ)| ≤ C * (T : ℝ) / logScale T ^ B

/-- Nonprincipal Siegel–Walfisz proposition, at every fixed
logarithmic conductor range and saving. -/
def NonprincipalSiegelWalfisz : Prop :=
  ∀ D B : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
    ∀ q ∈ Finset.Icc 2 ⌊logScale T ^ D⌋₊,
      ∀ χ ∈ primitiveSet q,
        ‖psiCharacterSum q T χ‖ ≤ C * (T : ℝ) / logScale T ^ B

/-- The sole character modulo one gives the Chebyshev `ψ` sum. -/
theorem psiCharacterSum_one (T : ℕ) :
    psiCharacterSum 1 T (1 : DirichletCharacter ℂ 1) = (Chebyshev.psi (T : ℝ) : ℂ) := by
  classical
  unfold psiCharacterSum Chebyshev.psi
  simp only [Nat.floor_natCast, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [MulChar.one_apply (isUnit_of_subsingleton (n : ZMod 1)), mul_one]

/-- The centered conductor-one character discrepancy is precisely the
ordinary prime number theorem error. -/
theorem norm_psiCharacterError_one (T : ℕ) :
    ‖psiCharacterError 1 T (1 : DirichletCharacter ℂ 1)‖ =
      |Chebyshev.psi (T : ℝ) - (T : ℝ)| := by
  classical
  rw [psiCharacterError, if_pos rfl, psiCharacterSum_one]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The ordinary-endpoint SW estimate contains a quantitative PNT. -/
theorem quantitativePNT_of_endpointSW (hSW : EndpointSiegelWalfisz) : QuantitativePNT := by
  intro B
  obtain ⟨C, hC, hbound⟩ := hSW 0 B
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with T hT
  have hq : 1 ∈ Finset.Icc 1 ⌊logScale T ^ 0⌋₊ := by simp
  have hχ : (1 : DirichletCharacter ℂ 1) ∈ primitiveSet 1 :=
    (mem_primitiveSet _).2 DirichletCharacter.isPrimitive_one_level_one
  have h := hT 1 hq 1 hχ
  simpa only [norm_psiCharacterError_one] using h

/-- Removing conductor one leaves precisely the nonprincipal sums. -/
theorem nonprincipalSW_of_endpointSW (hSW : EndpointSiegelWalfisz) :
    NonprincipalSiegelWalfisz := by
  intro D B
  obtain ⟨C, hC, hbound⟩ := hSW D B
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with T hT q hq χ hχ
  have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
  letI : NeZero q := ⟨by omega⟩
  have hχne : χ ≠ 1 := primitive_ne_one χ ((mem_primitiveSet χ).1 hχ) (by omega)
  have hq' : q ∈ Finset.Icc 1 ⌊logScale T ^ D⌋₊ :=
    Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hq).2⟩
  have h := hT q hq' χ hχ
  classical
  simpa [psiCharacterError, hχne] using h

/-- The two separately stated inputs recover ordinary-endpoint SW. -/
theorem endpointSW_of_components
    (hPNT : QuantitativePNT) (hnon : NonprincipalSiegelWalfisz) :
    EndpointSiegelWalfisz := by
  intro D B
  obtain ⟨C₁, hC₁, hP⟩ := hPNT B
  obtain ⟨C₂, hC₂, hN⟩ := hnon D B
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  filter_upwards [hP, hN] with T hP hN q hq χ hχ
  have hL : 0 ≤ logScale T := (logScale_ge_one T).trans' (by norm_num)
  have hbase : 0 ≤ (T : ℝ) / logScale T ^ B :=
    div_nonneg (Nat.cast_nonneg T) (pow_nonneg hL B)
  by_cases hq1 : q = 1
  · subst q
    have hχ1 : χ = 1 := Subsingleton.elim _ _
    subst χ
    rw [norm_psiCharacterError_one]
    calc
      _ ≤ C₁ * (T : ℝ) / logScale T ^ B := hP
      _ = C₁ * ((T : ℝ) / logScale T ^ B) := by ring
      _ ≤ (C₁ + C₂) * ((T : ℝ) / logScale T ^ B) := by
        apply mul_le_mul_of_nonneg_right _ hbase
        linarith
      _ = (C₁ + C₂) * (T : ℝ) / logScale T ^ B := by ring
  · have hq2 : 2 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
    letI : NeZero q := ⟨by omega⟩
    have hχne : χ ≠ 1 := primitive_ne_one χ ((mem_primitiveSet χ).1 hχ) (by omega)
    have hq' : q ∈ Finset.Icc 2 ⌊logScale T ^ D⌋₊ :=
      Finset.mem_Icc.mpr ⟨hq2, (Finset.mem_Icc.mp hq).2⟩
    have he := hN q hq' χ hχ
    classical
    simp only [psiCharacterError, if_neg hχne, sub_zero] at *
    calc
      _ ≤ C₂ * (T : ℝ) / logScale T ^ B := he
      _ = C₂ * ((T : ℝ) / logScale T ^ B) := by ring
      _ ≤ (C₁ + C₂) * ((T : ℝ) / logScale T ^ B) := by
        apply mul_le_mul_of_nonneg_right _ hbase
        linarith
      _ = (C₁ + C₂) * (T : ℝ) / logScale T ^ B := by ring

/-- Exact decomposition of the remaining endpoint distribution hypothesis. -/
theorem endpointSW_iff_components :
    EndpointSiegelWalfisz ↔ QuantitativePNT ∧ NonprincipalSiegelWalfisz :=
  ⟨fun h => ⟨quantitativePNT_of_endpointSW h, nonprincipalSW_of_endpointSW h⟩,
    fun h => endpointSW_of_components h.1 h.2⟩

/-- The same decomposition holds for the maximal formulation used in BV. -/
theorem maximalSW_iff_components :
    GPY.SmallConductors.SmallConductorSiegelWalfisz ↔
      QuantitativePNT ∧ NonprincipalSiegelWalfisz :=
  endpointSW_iff_maximal.symm.trans endpointSW_iff_components

#print axioms psiCharacterSum_one
#print axioms norm_psiCharacterError_one
#print axioms quantitativePNT_of_endpointSW
#print axioms endpointSW_iff_components
#print axioms maximalSW_iff_components

end GPY.SWComponents
