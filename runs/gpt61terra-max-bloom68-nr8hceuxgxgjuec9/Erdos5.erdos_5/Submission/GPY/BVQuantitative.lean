import Submission.GPY.BVEndpoint
import Submission.GPY.ScaleBounds

/-!
# A quantitative BV-to-GPY remainder implication

We prove that a precise bound for the standard endpoint discrepancy sum
implies an explicit uniform bound for every GPY prime-weighted local error.
`GPYMaxBV` is merely a proposition spelling out the desired maximal
Bombieri–Vinogradov estimate at the floored GPY level.  It is proved later
in `GPY.UnconditionalDistribution`, not introduced as an axiom.
-/

open Filter Real Finset
open scoped BigOperators Topology

namespace GPY.BVQuantitative

open GPY.Detector GPY.DivisorExpansion GPY.Progressions GPY.MaximalError
open GPY.BVEndpoint GPY.ScaleBounds GPY.Bridge

/-- Prime-weighted moment for one tuple and one shift. -/
noncomputable def primeMoment (X R ell h : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc X (2 * X), theta (n + h) * (truncated R ell S n) ^ 2

/-- Its exact reduced-root lcm main term. -/
noncomputable def primeLocalMain (X R ell h : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
    (gpyCoefficient R ell S d * gpyCoefficient R ell S e) *
      rootMain X (Nat.lcm d e) h S

/-- A simple log-power majorant for the explicit trivial progression bound. -/
theorem trivialConstant_le (X : ℕ) (hX : 1 ≤ X) :
    trivialConstant X ≤ 5 * (X : ℝ) * logScale X ^ 2 := by
  let L := logScale X
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hL : 1 ≤ L := logScale_ge_one X
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hlog : Real.log (3 * (X : ℝ)) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hXp)]
    have hxlog := Real.log_natCast_nonneg X
    dsimp [L, logScale]
    linarith
  have hmul1 := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 2 * X by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left hL2 (show (0 : ℝ) ≤ 4 * X by positivity)
  dsimp [trivialConstant]
  change 2 * (X : ℝ) * Real.log (3 * (X : ℝ)) + (X : ℝ) * L ^ 2 ≤
    5 * (X : ℝ) * L ^ 2
  nlinarith

/-- The exact log-saving exponent needed to obtain a `logScale(X)^(-t)`
prime-error bound by the proved Cauchy step. -/
def savingExponent (k ell t : ℕ) : ℕ :=
  4 * (k + ell) + (3 * k) ^ 2 + 2 + 2 * t

/-- A single numerical maximal-endpoint estimate, with an explicit exponent,
controls every GPY prime moment of a fixed tuple size uniformly in the
shift and in the tuple itself.  No BV theorem is used in the proof. -/
theorem prime_error_le_of_endpoint_bound (X H R k ell t h : ℕ) (S : Finset ℕ)
    (hX : 1 ≤ X) (hH : H ≤ X) (hR1 : 1 ≤ R) (hR : R ^ 2 ≤ X)
    (hh : h ≤ H) (hS : S.card = k)
    (hBV : (∑ q ∈ Finset.Icc 1 (R ^ 2), endpointMax (3 * X) q) ≤
      (X : ℝ) / logScale X ^ savingExponent k ell t) :
    |primeMoment X R ell h S - primeLocalMain X R ell h S| ≤
      4 * (X : ℝ) / logScale X ^ t := by
  let L := logScale X
  let P : ℕ := 4 * (k + ell) + (3 * k) ^ 2
  let B : ℕ := savingExponent k ell t
  let D : ℝ := primeMoment X R ell h S - primeLocalMain X R ell h S
  let E : ℝ := ∑ q ∈ Finset.Icc 1 (R ^ 2), maximalError X H q
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hL : 1 ≤ L := logScale_ge_one X
  have hLp : 0 < L := by linarith
  have hL0 : 0 ≤ L := hLp.le
  have hB : B = P + 2 + 2 * t := by dsimp [B, P, savingExponent]
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hR2pos : (0 : ℝ) < (R ^ 2 : ℕ) := by exact_mod_cast (show 0 < R ^ 2 by positivity)
  have hRX : R ≤ X := (Nat.le_self_pow (by norm_num : 2 ≠ 0) R).trans hR
  have hlogR0 : 0 ≤ Real.log (R : ℝ) := Real.log_natCast_nonneg R
  have hlogR : Real.log (R : ℝ) ≤ L := by
    have h := Real.log_le_log hRpos (show (R : ℝ) ≤ X by exact_mod_cast hRX)
    dsimp [L, logScale]
    linarith
  have hlogR2 : 0 ≤ 1 + Real.log ((R ^ 2 : ℕ) : ℝ) := by
    have := Real.log_natCast_nonneg (R ^ 2)
    linarith
  have hlogR2le : 1 + Real.log ((R ^ 2 : ℕ) : ℝ) ≤ L := by
    have h := Real.log_le_log hR2pos (show ((R ^ 2 : ℕ) : ℝ) ≤ X by exact_mod_cast hR)
    dsimp [L, logScale]
    linarith
  have hfactor : (Real.log (R : ℝ) ^ (S.card + ell)) ^ 4 *
      (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ ((3 * S.card) ^ 2) ≤ L ^ P := by
    rw [hS]
    calc
      _ ≤ (L ^ (k + ell)) ^ 4 * L ^ ((3 * k) ^ 2) := by gcongr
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
  have hcs := gpy_prime_error_sq_le_explicit X H R ell h S hX hH hh hR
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

/-- **Unproved proposition**: maximal Bombieri–Vinogradov, restricted to the
levels used by this development.  Classical BV with arbitrary log savings
and level below `1/2` implies it (absorbing constants by one extra log). -/
def GPYMaxBV : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < 1 / 4 → ∀ B : ℕ,
    ∀ᶠ X : ℕ in atTop,
      (∑ q ∈ Finset.Icc 1 (level δ X ^ 2), endpointMax (3 * X) q) ≤
        (X : ℝ) / logScale X ^ B

/-- Under the explicitly stated BV proposition, the prime moment error is
uniformly `O(X/logScale(X)^t)` for each fixed tuple size and each fixed
`t`, including all shifts in the logarithmic window. -/
theorem eventually_prime_error_le (hBV : GPYMaxBV)
    (eta δ : ℝ) (heta : 0 < eta) (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (k ell t : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, S.card = k → ∀ h ≤ window eta X,
      |primeMoment X (level δ X) ell h S - primeLocalMain X (level δ X) ell h S| ≤
        4 * (X : ℝ) / logScale X ^ t := by
  have hlevel := tendsto_log_level_atTop δ hδq
  filter_upwards [eventually_ge_atTop 1, eventually_window_le eta heta,
    hlevel.eventually_ge_atTop 1, hBV δ hδ hδq (savingExponent k ell t)] with X hX hH hlog hE
  have hR1 : 1 ≤ level δ X := by
    by_contra hn
    have hR0 : level δ X = 0 := by omega
    rw [hR0] at hlog
    norm_num at hlog
  intro S hS h hh
  exact prime_error_le_of_endpoint_bound X (window eta X) (level δ X) k ell t h S
    hX hH hR1 (level_sq_le_X δ hδ.le X hX) hh hS hE

#print axioms trivialConstant_le
#print axioms prime_error_le_of_endpoint_bound
#print axioms eventually_prime_error_le

end GPY.BVQuantitative
