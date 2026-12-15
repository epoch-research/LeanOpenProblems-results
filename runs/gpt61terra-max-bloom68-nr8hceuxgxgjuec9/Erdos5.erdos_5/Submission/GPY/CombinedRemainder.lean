import Submission.GPY.CombinedLocal

/-!
# Elementary and progression-error bounds for combined GPY weights

A finite combination of high-degree GPY coefficients is uniformly bounded
by a fixed constant times `(log R)^k`.  The generic divisor-expansion and
Cauchy estimates apply to the combined weight without any positivity
assumption on its coefficients.  The prime error still depends on the
explicit maximal progression discrepancy.
-/

open Complex Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators ArithmeticFunction
set_option maxHeartbeats 7000000
namespace GPY.CombinedRemainder
open GPY.MixedCombination GPY.CombinedLocal GPY.DivisorExpansion GPY.Detector
open GPY.ErrorMultiplicity GPY.ErrorHarmonic GPY.Unweighted GPY.WeightedErrors
open GPY.Progressions GPY.MaximalError GPY.TrivialProgression GPY.FinitePrimePositive
open GPY.RootDensity GPY.FullLocalDiagonal GPY.SelbergBridge GPY.GenericDiagonal

/-- An `L¹` bound for the fixed real combination coefficients. -/
noncomputable def coefficientL1 (I : Finset ℕ) (c : ℕ → ℝ) : ℝ := ∑ i ∈ I, |c i|

theorem coefficientL1_nonneg (I : Finset ℕ) (c : ℕ → ℝ) : 0 ≤ coefficientL1 I c := by
  unfold coefficientL1
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- The normalized combination is bounded by `‖c‖₁ (log R)^k` on its
divisor range, uniformly in the tuple. -/
theorem abs_combinedCoefficient_le (R k : ℕ) (S : Finset ℕ) (I : Finset ℕ)
    (degree : ℕ → ℕ) (c : ℕ → ℝ) (hR : 2 ≤ R) (hk : S.card = k)
    (d : ℕ) (hd : d ∈ Finset.Icc 1 R) :
    |combinedCoefficient R S I degree c d| ≤
      coefficientL1 I c * Real.log (R : ℝ) ^ k := by
  let L : ℝ := Real.log (R : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hterm (i : ℕ) :
      |(c i / L ^ degree i) * gpyCoefficient R (degree i) S d| ≤ |c i| * L ^ k := by
    have hg := abs_gpyCoefficient_le R (degree i) S d hd
    rw [hk] at hg
    rw [abs_mul, abs_div, abs_of_pos (pow_pos hL _)]
    have hm := mul_le_mul_of_nonneg_left hg
      (div_nonneg (abs_nonneg (c i)) (pow_nonneg hL.le (degree i)))
    calc
      _ ≤ (|c i| / L ^ degree i) * L ^ (k + degree i) := hm
      _ = |c i| * L ^ k := by rw [pow_add]; field_simp
  unfold combinedCoefficient
  calc
    _ ≤ ∑ i ∈ I, |(c i / L ^ degree i) * gpyCoefficient R (degree i) S d| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, |c i| * L ^ k := Finset.sum_le_sum (fun i hi => hterm i)
    _ = _ := by unfold coefficientL1; rw [Finset.sum_mul]

/-- Prime-weighted square moment for any divisor coefficient. -/
noncomputable def generalPrimeMoment (X R h : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc X (2 * X), theta (n + h) * (divisorWeight (Finset.Icc 1 R) w S n) ^ 2

/-- Its exact reduced-root local main term at interval length `X`. -/
noncomputable def generalPrimeLocal (X R h : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
    (w d * w e) * rootMain X (Nat.lcm d e) h S

/-- The prime local form is linear in the interval length. -/
theorem generalPrimeLocal_linear (X R h : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    generalPrimeLocal X R h S w = (X : ℝ) * primeLocalForm R h S w := by
  unfold generalPrimeLocal primeLocalForm rootMain
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  push_cast
  ring

/-- Exact connection to the squarefree primorial quadratic form. -/
theorem generalPrimeLocal_eq_quadratic (X R h : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hsupp : ∀ d, ¬ Squarefree d → w d = 0) :
    generalPrimeLocal X R h S w = (X : ℝ) *
      localQuadratic (primorial R) (primeDensity S h) (paddedWeight R w) := by
  rw [generalPrimeLocal_linear, primeLocalForm_eq_primorial R h S w hsupp]

/-- General finite unweighted remainder for a squarefree-supported bounded
coefficient, with no prime-distribution input. -/
theorem general_unweighted_error_le (X R : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hw : ∀ d ∈ Finset.Icc 1 R, |w d| ≤ B)
    (hsupp : ∀ d, ¬ Squarefree d → w d = 0) :
    |(∑ n ∈ Finset.Ioc X (2 * X), (divisorWeight (Finset.Icc 1 R) w S n) ^ 2) -
      unweightedMain X R S w| ≤
        2 * B ^ 2 * (R ^ 2 : ℕ) * (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (3 * S.card) := by
  have hb := sum_rootWeight_le R (R ^ 2) S w B hB hw hsupp
  have hm := unweighted_error_grouped X R S w
  calc
    _ ≤ 2 * ∑ q ∈ Finset.Icc 1 (R ^ 2), rootWeight R S w q := hm
    _ ≤ 2 * (B ^ 2 * (R ^ 2 : ℕ) * (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ (3 * S.card)) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

/-- General finite prime-moment Cauchy bound with an arbitrary bounded,
squarefree-supported coefficient. -/
theorem general_prime_error_sq_le (X H R h : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hX : 1 ≤ X) (hH : H ≤ X) (hh : h ≤ H) (hR : R ^ 2 ≤ X)
    (B : ℝ) (hB : 0 ≤ B) (hw : ∀ d ∈ Finset.Icc 1 R, |w d| ≤ B)
    (hsupp : ∀ d, ¬ Squarefree d → w d = 0) :
    (generalPrimeMoment X R h S w - generalPrimeLocal X R h S w) ^ 2 ≤
      (B ^ 4 * (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ ((3 * S.card) ^ 2)) *
        (trivialConstant X * ∑ q ∈ Finset.Icc 1 (R ^ 2), maximalError X H q) := by
  have hE : ∀ q a : ℕ, 0 < q → q ≤ R ^ 2 → a < q → Nat.Coprime (a + h) q →
      |progressionError X q a h| ≤ maximalError X H q := by
    intro q a hq hqR ha hc
    exact progressionError_le_maximal X H q h a hh ha hc
  have hEnonneg : ∀ q ∈ Finset.Icc 1 (R ^ 2), 0 ≤ maximalError X H q := by
    intro q hq
    exact maximalError_nonneg X H q
  have htrivial : ∀ q ∈ Finset.Icc 1 (R ^ 2),
      (q : ℝ) * maximalError X H q ≤ trivialConstant X := by
    intro q hq
    have hq' := Finset.mem_Icc.mp hq
    exact maximalError_trivial X H q hX hH (by omega) (hq'.2.trans hR)
  have herr := prime_error_sq_le X R h S w (maximalError X H) (trivialConstant X)
    hR hE hEnonneg htrivial
  have hfactor := lcmWeight_sq_harmonic_le R h (R ^ 2) S w B hB hw hsupp
  have hsum : 0 ≤ ∑ q ∈ Finset.Icc 1 (R ^ 2), maximalError X H q :=
    Finset.sum_nonneg hEnonneg
  exact herr.trans (mul_le_mul_of_nonneg_right hfactor
    (mul_nonneg (trivialConstant_nonneg X) hsum))

#print axioms coefficientL1_nonneg
#print axioms abs_combinedCoefficient_le
#print axioms generalPrimeLocal_linear
#print axioms generalPrimeLocal_eq_quadratic
#print axioms general_unweighted_error_le
#print axioms general_prime_error_sq_le
end GPY.CombinedRemainder
