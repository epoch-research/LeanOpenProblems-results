import Submission.GPY.CombinedRemainder
import Submission.GPY.PrimeAsymptoticReduction
import Submission.GPY.MassAsymptoticReduction

/-!
# Uniform remainder estimates for finite combined weights

The elementary mass remainder is negligible at the GPY level.  Assuming the
explicit maximal BV proposition already reduced to small-conductor
Siegel--Walfisz elsewhere, each combined prime moment has arbitrary
logarithmic savings.  The argument works for any fixed finite coefficients.
-/

open Complex Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 8000000
namespace GPY.CombinedAsymptoticErrors
open GPY.CombinedRemainder GPY.MixedCombination GPY.DivisorExpansion GPY.Detector
open GPY.Unweighted GPY.WeightedErrors GPY.Progressions GPY.MaximalError GPY.BVEndpoint
open GPY.BVQuantitative GPY.ScaleBounds GPY.Bridge GPY.PrimeAsymptoticReduction GPY.LocalUniformInput

/-- Uniform eventual bound by a fixed power of the positive logarithmic scale.
The coefficient-dependent factor is absorbed into one extra log power. -/
theorem eventually_combinedCoefficient_le (δ : ℝ) (hδ : 0 ≤ δ) (hδq : δ < 1 / 4)
    (k : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ) :
    ∀ᶠ X : ℕ in atTop, 2 ≤ level δ X ∧
      ∀ S : Finset ℕ, S.card = k → ∀ d ∈ Finset.Icc 1 (level δ X),
        |combinedCoefficient (level δ X) S I degree c d| ≤ logScale X ^ (k + 1) := by
  let C := coefficientL1 I c
  have hC : 0 ≤ C := coefficientL1_nonneg I c
  have hlevel := tendsto_level_atTop δ hδq
  have hlog := tendsto_logScale_atTop
  filter_upwards [eventually_ge_atTop 1, hlevel.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop C] with X hX hR hCX
  let R := level δ X
  have hR2X : R ^ 2 ≤ X := level_sq_le_X δ hδ X hX
  have hRX : R ≤ X := (Nat.le_self_pow (by norm_num : 2 ≠ 0) R).trans hR2X
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hlogR0 : 0 ≤ Real.log (R : ℝ) := Real.log_natCast_nonneg R
  have hlogR : Real.log (R : ℝ) ≤ logScale X := by
    have h := Real.log_le_log hRpos (show (R : ℝ) ≤ X by exact_mod_cast hRX)
    dsimp [logScale]
    linarith
  have hLX : 0 ≤ logScale X := (logScale_ge_one X).trans' (by norm_num)
  refine ⟨hR, ?_⟩
  intro S hS d hd
  have hb := abs_combinedCoefficient_le R k S I degree c hR hS d hd
  calc
    _ ≤ C * Real.log (R : ℝ) ^ k := hb
    _ ≤ logScale X * logScale X ^ k := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- A single endpoint discrepancy bound gives an arbitrary logarithmic saving
for any bounded squarefree-supported coefficient. -/
theorem general_prime_error_le_of_endpoint_bound (X H R k t h : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hX : 1 ≤ X) (hH : H ≤ X) (hR1 : 1 ≤ R) (hR : R ^ 2 ≤ X)
    (hh : h ≤ H) (hS : S.card = k)
    (hw : ∀ d ∈ Finset.Icc 1 R, |w d| ≤ logScale X ^ (k + 1))
    (hsupp : ∀ d, ¬ Squarefree d → w d = 0)
    (hBV : (∑ q ∈ Finset.Icc 1 (R ^ 2), endpointMax (3 * X) q) ≤
      (X : ℝ) / logScale X ^ savingExponent k 1 t) :
    |generalPrimeMoment X R h S w - generalPrimeLocal X R h S w| ≤
      4 * (X : ℝ) / logScale X ^ t := by
  let L := logScale X
  let P : ℕ := 4 * (k + 1) + (3 * k) ^ 2
  let B : ℕ := savingExponent k 1 t
  let D : ℝ := generalPrimeMoment X R h S w - generalPrimeLocal X R h S w
  let E : ℝ := ∑ q ∈ Finset.Icc 1 (R ^ 2), maximalError X H q
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hL : 1 ≤ L := logScale_ge_one X
  have hLp : 0 < L := by linarith
  have hL0 : 0 ≤ L := hLp.le
  have hB : B = P + 2 + 2 * t := by dsimp [B, P, savingExponent]
  have hR2pos : (0 : ℝ) < (R ^ 2 : ℕ) := by exact_mod_cast (show 0 < R ^ 2 by positivity)
  have hlogR2 : 0 ≤ 1 + Real.log ((R ^ 2 : ℕ) : ℝ) := by
    have := Real.log_natCast_nonneg (R ^ 2)
    linarith
  have hlogR2le : 1 + Real.log ((R ^ 2 : ℕ) : ℝ) ≤ L := by
    have h := Real.log_le_log hR2pos (show ((R ^ 2 : ℕ) : ℝ) ≤ X by exact_mod_cast hR)
    dsimp [L, logScale]
    linarith
  have hfactor : (L ^ (k + 1)) ^ 4 *
      (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ ((3 * S.card) ^ 2) ≤ L ^ P := by
    rw [hS]
    calc
      _ ≤ (L ^ (k + 1)) ^ 4 * L ^ ((3 * k) ^ 2) := by gcongr
      _ = L ^ P := by
        dsimp [P]
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
  have hE0 : 0 ≤ E := by
    dsimp [E]
    exact Finset.sum_nonneg (fun q hq => maximalError_nonneg X H q)
  have hE : E ≤ 2 * ((X : ℝ) / L ^ B) := by
    calc
      _ ≤ 2 * ∑ q ∈ Finset.Icc 1 (R ^ 2), endpointMax (3 * X) q :=
        sum_maximalError_le_endpointMax X H (R ^ 2) hH
      _ ≤ 2 * ((X : ℝ) / L ^ B) := mul_le_mul_of_nonneg_left hBV (by norm_num)
  have hC := trivialConstant_le X hX
  have hcs := general_prime_error_sq_le X H R h S w hX hH hh hR (L ^ (k + 1))
    (pow_nonneg hL0 _) hw hsupp
  change D ^ 2 ≤ _ at hcs
  have hcs' : D ^ 2 ≤ L ^ P * ((5 * (X : ℝ) * L ^ 2) * (2 * ((X : ℝ) / L ^ B))) := by
    calc
      _ ≤ _ := hcs
      _ ≤ L ^ P * ((5 * (X : ℝ) * L ^ 2) * (2 * ((X : ℝ) / L ^ B))) := by
        gcongr
        exact mul_nonneg (trivialConstant_nonneg X) hE0
  have heq : L ^ P * ((5 * (X : ℝ) * L ^ 2) * (2 * ((X : ℝ) / L ^ B))) =
      10 * (X : ℝ) ^ 2 / (L ^ t) ^ 2 := by
    rw [hB, pow_add, pow_add, pow_mul]
    field_simp
    <;> ring
  rw [heq] at hcs'
  have hbound : 0 ≤ 4 * (X : ℝ) / L ^ t := by positivity
  apply abs_le_of_sq_le_sq _ hbound
  calc
    D ^ 2 ≤ 10 * (X : ℝ) ^ 2 / (L ^ t) ^ 2 := hcs'
    _ ≤ (4 * (X : ℝ) / L ^ t) ^ 2 := by
      have hden : 0 < (L ^ t) ^ 2 := by positivity
      rw [div_pow]
      apply div_le_div_of_nonneg_right _ hden.le
      nlinarith [sq_nonneg (X : ℝ)]

/-- Under maximal BV, every combined prime error is uniformly smaller than
`4 X / logScale(X)^t`, for any fixed saving exponent. -/
theorem eventually_combined_prime_error (hBV : GPYMaxBV)
    (eta δ : ℝ) (heta : 0 < eta) (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (k t : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, S.card = k → ∀ h ≤ window eta X,
      |generalPrimeMoment X (level δ X) h S (combinedCoefficient (level δ X) S I degree c) -
        generalPrimeLocal X (level δ X) h S (combinedCoefficient (level δ X) S I degree c)| ≤
          4 * (X : ℝ) / logScale X ^ t := by
  filter_upwards [eventually_ge_atTop 1, eventually_window_le eta heta,
    eventually_combinedCoefficient_le δ hδ.le hδq k I degree c,
    hBV δ hδ hδq (savingExponent k 1 t)] with X hX hH ⟨hR, hw⟩ hE
  intro S hS h hh
  exact general_prime_error_le_of_endpoint_bound X (window eta X) (level δ X) k t h S _
    hX hH (by omega) (level_sq_le_X δ hδ.le X hX) hh hS (hw S hS)
    (combinedCoefficient_squarefree_support _ _ _ _ _) hE

/-- The combined unweighted error is uniformly bounded by a fixed log power
times `sqrt X` at the GPY level. -/
theorem eventually_combined_unweighted_error (δ : ℝ) (hδ : 0 ≤ δ) (hδq : δ < 1 / 4)
    (k : ℕ) (I : Finset ℕ) (degree : ℕ → ℕ) (c : ℕ → ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, S.card = k →
      |(∑ n ∈ Finset.Ioc X (2 * X),
          (combinedTruncated (level δ X) S I degree c n) ^ 2) -
        unweightedMain X (level δ X) S (combinedCoefficient (level δ X) S I degree c)| ≤
          2 * logScale X ^ (2 * (k + 1) + 3 * k) * Real.sqrt (X : ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_combinedCoefficient_le δ hδ hδq k I degree c] with X hX ⟨hR, hw⟩ S hS
  let R := level δ X
  let L := logScale X
  let Z := Real.sqrt (X : ℝ)
  let m := 2 * (k + 1) + 3 * k
  have hL : 1 ≤ L := logScale_ge_one X
  have hL0 : 0 ≤ L := by linarith
  have hR2X : R ^ 2 ≤ X := level_sq_le_X δ hδ X hX
  have hR2pos : (0 : ℝ) < (R ^ 2 : ℕ) := by exact_mod_cast (show 0 < R ^ 2 by positivity)
  have hlogR2 : 0 ≤ 1 + Real.log ((R ^ 2 : ℕ) : ℝ) := by
    have := Real.log_natCast_nonneg (R ^ 2)
    linarith
  have hlogR2le : 1 + Real.log ((R ^ 2 : ℕ) : ℝ) ≤ L := by
    have h := Real.log_le_log hR2pos (show ((R ^ 2 : ℕ) : ℝ) ≤ X by exact_mod_cast hR2X)
    dsimp [L, logScale]
    linarith
  have hRroot : ((R ^ 2 : ℕ) : ℝ) ≤ Z := by
    simpa only [Nat.cast_pow] using level_sq_le_sqrt δ hδ X hX
  have hpoly : (L ^ (k + 1)) ^ 2 *
      (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (3 * k) ≤ L ^ m := by
    calc
      _ ≤ (L ^ (k + 1)) ^ 2 * L ^ (3 * k) := by gcongr
      _ = L ^ m := by
        dsimp [m]
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
  have hb := general_unweighted_error_le X R S (combinedCoefficient R S I degree c)
    (L ^ (k + 1)) (pow_nonneg hL0 _) (hw S hS)
    (combinedCoefficient_squarefree_support _ _ _ _ _)
  rw [hS] at hb
  change |(∑ n ∈ Finset.Ioc X (2 * X),
      (divisorWeight (Finset.Icc 1 R) (combinedCoefficient R S I degree c) S n) ^ 2) -
    unweightedMain X R S (combinedCoefficient R S I degree c)| ≤ _
  calc
    _ ≤ 2 * (L ^ (k + 1)) ^ 2 * (R ^ 2 : ℕ) *
      (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (3 * k) := hb
    _ = 2 * ((L ^ (k + 1)) ^ 2 *
      (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (3 * k)) * (R ^ 2 : ℕ) := by ring
    _ ≤ 2 * L ^ m * Z := by gcongr

#print axioms eventually_combinedCoefficient_le
#print axioms general_prime_error_le_of_endpoint_bound
#print axioms eventually_combined_prime_error
#print axioms eventually_combined_unweighted_error
end GPY.CombinedAsymptoticErrors
