import Submission.GPY.LargeConductors
import Submission.GPY.VaughanFinite
import Submission.GPY.VaughanTypeI

/-!
# Ordinary-endpoint and maximal small-conductor Siegel–Walfisz

`GPY.SmallConductors.SmallConductorSiegelWalfisz` is stated with a maximum
over all endpoints.  This file proves that this is equivalent to the usual
single-endpoint formulation, with arbitrary fixed logarithmic conductor
ranges and savings.  The proof treats endpoints below `sqrt(T)` trivially,
and enlarges the logarithmic conductor range for the remaining endpoints.
Neither form of Siegel–Walfisz is proved or postulated as an axiom here.
-/

open Finset Filter Real
open scoped BigOperators Topology ArithmeticFunction

set_option maxHeartbeats 2000000

namespace GPY.EndpointSW

open GPY.ScaleBounds GPY.SmallConductors GPY.PrimitiveCharacter
open GPY.PrimePowersCharacters GPY.CharacterConvolution GPY.VaughanFinite
open GPY.VaughanTypeI GPY.BVViaPsi GPY.PrimeAsymptoticReduction

/-- **Unproved ordinary-endpoint Siegel–Walfisz proposition.**  This is the
standard character-sum form, including the centered conductor-one case. -/
def EndpointSiegelWalfisz : Prop :=
  ∀ D B : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
    ∀ q ∈ Finset.Icc 1 ⌊logScale T ^ D⌋₊,
      ∀ χ ∈ primitiveSet q,
        ‖psiCharacterError q T χ‖ ≤ C * (T : ℝ) / logScale T ^ B

/-- A trivial characterwise bound, valid without any distribution theorem. -/
theorem psiCharacterError_trivial (q y : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖psiCharacterError q y χ‖ ≤ 2 * (y : ℝ) * logScale y := by
  classical
  have hL : 0 ≤ logScale y := (logScale_ge_one y).trans' (by norm_num)
  have hsum : ‖psiCharacterSum q y χ‖ ≤ (y : ℝ) * logScale y := by
    rw [psiCharacterSum_eq_characterSum]
    apply characterSum_le_length q y Λ χ (logScale y) hL
    intro n hn
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (log_nat_le_logScale (Finset.mem_Icc.mp hn).2)
  have hcenter : ‖(if χ = 1 then (y : ℂ) else 0)‖ ≤ (y : ℝ) := by
    split_ifs <;> simp
  have htri : ‖psiCharacterError q y χ‖ ≤ ‖psiCharacterSum q y χ‖ + (y : ℝ) := by
    unfold psiCharacterError
    exact (norm_sub_le _ _).trans (add_le_add_right hcenter _)
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have hLy : 1 ≤ logScale y := logScale_ge_one y
  nlinarith

/-- If `T ≤ y²`, logarithmic scales differ by at most a factor two. -/
theorem logScale_le_double_of_le_square (T y : ℕ) (hy : 1 ≤ y)
    (hTy : T ≤ y ^ 2) : logScale T ≤ 2 * logScale y := by
  by_cases hT : T = 0
  · subst T
    have h := logScale_ge_one y
    dsimp only [logScale] at h
    simp only [logScale, Nat.cast_zero, Real.log_zero, add_zero]
    linarith
  have hTp : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero hT
  have hTyR : (T : ℝ) ≤ (y : ℝ) ^ 2 := by exact_mod_cast hTy
  have hlog := Real.log_le_log hTp hTyR
  rw [Real.log_pow] at hlog
  dsimp [logScale]
  push_cast at hlog
  linarith

/-- A square-root endpoint is smaller than `T` divided by every fixed power
of the logarithmic scale. -/
theorem eventually_two_sqrt_le_div_logScale (B : ℕ) :
    ∀ᶠ T : ℕ in atTop,
      2 * Real.sqrt (T : ℝ) ≤ (T : ℝ) / logScale T ^ B := by
  have h := eventually_powerLevel_sqrt_error (0 : ℝ) (by norm_num) B 2 (by norm_num)
  filter_upwards [h] with T hT
  simpa only [Real.rpow_zero, Nat.floor_one, Nat.cast_one, one_mul] using hT

/-- The maximal formulation immediately implies the ordinary-endpoint one. -/
theorem endpointSW_of_maximal (hSW : SmallConductorSiegelWalfisz) :
    EndpointSiegelWalfisz := by
  intro D B
  obtain ⟨C, hC, hbound⟩ := hSW D B
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with T hT q hq χ hχ
  exact (psiCharacterError_le_max χ le_rfl).trans (hT q hq χ hχ)

/-- The ordinary-endpoint formulation supplies the maximal one after a
harmless enlargement of the conductor exponent and constant. -/
theorem maximalSW_of_endpoint (hSW : EndpointSiegelWalfisz) :
    SmallConductorSiegelWalfisz := by
  intro D B
  obtain ⟨C, hC, hbound⟩ := hSW (2 * D) B
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hbound
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
    (tendsto_logScale_atTop.eventually_ge_atTop 2)
  let J : ℕ := max 1 (max M K)
  let A : ℝ := 1 + C * (2 : ℝ) ^ B
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  have hsqrt := eventually_two_sqrt_le_div_logScale (B + 1)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (J ^ 2), hsqrt] with
    T hT hTJ hsqrtT
  intro q hq χ hχ
  unfold psiCharacterMax
  apply Finset.sup'_le
  intro y hy
  have hyT : y ≤ T := (Finset.mem_Icc.mp hy).2
  have hLp : 0 < logScale T := by have := logScale_ge_one T; linarith
  have hbase : 0 ≤ (T : ℝ) / logScale T ^ B := by positivity
  have hAone : 1 ≤ A := by
    dsimp [A]
    have h : 0 ≤ C * (2 : ℝ) ^ B := by positivity
    linarith
  by_cases hy2 : y ^ 2 ≤ T
  · have hyroot : (y : ℝ) ≤ Real.sqrt (T : ℝ) := by
      apply (Real.le_sqrt (Nat.cast_nonneg y) (Nat.cast_nonneg T)).2
      exact_mod_cast hy2
    have hyL : logScale y ≤ logScale T := logScale_mono hyT
    have hLy0 : 0 ≤ logScale y := by have := logScale_ge_one y; linarith
    have hprod : (y : ℝ) * logScale y ≤ Real.sqrt (T : ℝ) * logScale T :=
      mul_le_mul hyroot hyL hLy0 (Real.sqrt_nonneg _)
    have hsmall : ‖psiCharacterError q y χ‖ ≤ (T : ℝ) / logScale T ^ B := by
      calc
        _ ≤ 2 * (y : ℝ) * logScale y := psiCharacterError_trivial q y χ
        _ ≤ (2 * Real.sqrt (T : ℝ)) * logScale T := by nlinarith
        _ ≤ ((T : ℝ) / logScale T ^ (B + 1)) * logScale T :=
          mul_le_mul_of_nonneg_right hsqrtT hLp.le
        _ = (T : ℝ) / logScale T ^ B := by
          rw [pow_succ]
          field_simp
    calc
      _ ≤ (T : ℝ) / logScale T ^ B := hsmall
      _ ≤ A * ((T : ℝ) / logScale T ^ B) := by
        simpa using mul_le_mul_of_nonneg_right hAone hbase
      _ = A * (T : ℝ) / logScale T ^ B := by ring
  · have hTy : T ≤ y ^ 2 := by omega
    have hJy : J ≤ y := by nlinarith
    have hyM : M ≤ y := (le_max_left M K).trans ((le_max_right 1 (max M K)).trans hJy)
    have hyK : K ≤ y := (le_max_right M K).trans ((le_max_right 1 (max M K)).trans hJy)
    have hy1 : 1 ≤ y := (le_max_left 1 (max M K)).trans hJy
    have hLy2 : 2 ≤ logScale y := hK y hyK
    have hLypos : 0 < logScale y := by linarith
    have hdouble := logScale_le_double_of_le_square T y hy1 hTy
    have hLTle : logScale T ≤ logScale y ^ 2 := by nlinarith
    have hqreal : (q : ℝ) ≤ logScale T ^ D := by
      have hq' := (Finset.mem_Icc.mp hq).2
      have hfloor : ((⌊logScale T ^ D⌋₊ : ℕ) : ℝ) ≤ logScale T ^ D :=
        Nat.floor_le (pow_nonneg hLp.le _)
      have hqcast : (q : ℝ) ≤ ((⌊logScale T ^ D⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast hq'
      exact hqcast.trans hfloor
    have hqreal' : (q : ℝ) ≤ logScale y ^ (2 * D) := by
      calc
        _ ≤ logScale T ^ D := hqreal
        _ ≤ (logScale y ^ 2) ^ D :=
          pow_le_pow_left₀ hLp.le hLTle D
        _ = logScale y ^ (2 * D) := by rw [pow_mul]
    have hqy : q ∈ Finset.Icc 1 ⌊logScale y ^ (2 * D)⌋₊ := by
      apply Finset.mem_Icc.mpr
      exact ⟨(Finset.mem_Icc.mp hq).1, Nat.le_floor hqreal'⟩
    have he := hM y hyM q hqy χ hχ
    have hyR : (y : ℝ) ≤ T := by exact_mod_cast hyT
    have hLypow : 0 < logScale y ^ B := pow_pos hLypos _
    have hLTpow : 0 < logScale T ^ B := pow_pos hLp _
    have hpow : logScale T ^ B ≤ (2 : ℝ) ^ B * logScale y ^ B := by
      have hp := pow_le_pow_left₀ hLp.le hdouble B
      simpa only [mul_pow] using hp
    have hrec : 1 / logScale y ^ B ≤ (2 : ℝ) ^ B / logScale T ^ B := by
      apply (div_le_div_iff₀ hLypow hLTpow).2
      simpa only [one_mul] using hpow
    have hCTr : 0 ≤ C * (T : ℝ) := by positivity
    calc
      _ ≤ C * (y : ℝ) / logScale y ^ B := he
      _ ≤ C * (T : ℝ) / logScale y ^ B :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hyR hC) hLypow.le
      _ = (C * (T : ℝ)) * (1 / logScale y ^ B) := by ring
      _ ≤ (C * (T : ℝ)) * ((2 : ℝ) ^ B / logScale T ^ B) :=
        mul_le_mul_of_nonneg_left hrec hCTr
      _ = (C * (2 : ℝ) ^ B) * ((T : ℝ) / logScale T ^ B) := by ring
      _ ≤ A * ((T : ℝ) / logScale T ^ B) := by
        apply mul_le_mul_of_nonneg_right _ hbase
        dsimp [A]
        linarith
      _ = A * (T : ℝ) / logScale T ^ B := by ring

/-- The two precise formulations are logically equivalent. -/
theorem endpointSW_iff_maximal : EndpointSiegelWalfisz ↔ SmallConductorSiegelWalfisz :=
  ⟨maximalSW_of_endpoint, endpointSW_of_maximal⟩

#print axioms psiCharacterError_trivial
#print axioms logScale_le_double_of_le_square
#print axioms maximalSW_of_endpoint
#print axioms endpointSW_iff_maximal

end GPY.EndpointSW
