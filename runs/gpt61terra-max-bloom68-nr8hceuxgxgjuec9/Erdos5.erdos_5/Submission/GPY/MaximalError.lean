import Submission.GPY.TrivialProgression
import Submission.GPY.ErrorHarmonic

/-!
# A concrete maximal progression error and GPY's finite error bound

The maximum below ranges over all shifts `h ≤ H` and all residue classes
whose translated class is coprime to `q`.  It is an explicit finite quantity,
not an axiom.  We establish the trivial bound required for Cauchy–Schwarz,
and combine it with the verified squarefree harmonic estimate.

No smallness of the total maximal error is claimed in this finite-estimate
file.  The fixed-power Bombieri–Vinogradov input is proved later in
`GPY.UnconditionalDistribution`.
-/

open Finset
open scoped BigOperators

namespace GPY.MaximalError

open GPY.Progressions GPY.WeightedErrors GPY.DivisorExpansion
open GPY.TrivialProgression GPY.ErrorHarmonic

/-- Ignore non-reduced translated classes, exactly as the GPY moment does. -/
noncomputable def reducedError (X q h a : ℕ) : ℝ :=
  if Nat.Coprime (a + h) q then |progressionError X q a h| else 0

/-- A nonempty finite index set for the maximal error.  The inserted pair is
already in the rectangular box when `q > 0`. -/
def errorIndices (H q : ℕ) : Finset (ℕ × ℕ) :=
  insert (0, 0) ((Finset.Icc 0 H) ×ˢ Finset.range q)

/-- The maximum over translated reduced classes, uniform in `h ≤ H`. -/
noncomputable def maximalError (X H q : ℕ) : ℝ :=
  (errorIndices H q).sup' (Finset.insert_nonempty _ _)
    (fun ha => reducedError X q ha.1 ha.2)

/-- A concrete uniform upper bound for `q` times each discrepancy. -/
noncomputable def trivialConstant (X : ℕ) : ℝ :=
  2 * (X : ℝ) * Real.log (3 * (X : ℝ)) +
    (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2

theorem trivialConstant_nonneg (X : ℕ) : 0 ≤ trivialConstant X := by
  have hlog : 0 ≤ Real.log (3 * (X : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.log_natCast_nonneg (3 * X)
  unfold trivialConstant
  positivity

theorem maximalError_nonneg (X H q : ℕ) : 0 ≤ maximalError X H q := by
  have hm := Finset.le_sup' (fun ha => reducedError X q ha.1 ha.2)
    (show (0, 0) ∈ errorIndices H q by simp [errorIndices])
  have hr : 0 ≤ reducedError X q 0 0 := by
    unfold reducedError
    split_ifs <;> positivity
  exact hr.trans hm

/-- Every reduced discrepancy in the box is bounded by the maximum. -/
theorem progressionError_le_maximal (X H q h a : ℕ) (hh : h ≤ H) (ha : a < q)
    (hc : Nat.Coprime (a + h) q) :
    |progressionError X q a h| ≤ maximalError X H q := by
  have hi : (h, a) ∈ errorIndices H q := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hh⟩,
      Finset.mem_range.mpr ha⟩
  have hm := Finset.le_sup' (fun ha => reducedError X q ha.1 ha.2) hi
  change reducedError X q h a ≤ maximalError X H q at hm
  rw [reducedError, if_pos hc] at hm
  exact hm

/-- The maximum itself satisfies the uniform elementary `C(X)/q` bound. -/
theorem maximalError_trivial (X H q : ℕ) (hX : 1 ≤ X) (hH : H ≤ X)
    (hq : 0 < q) (hqX : q ≤ X) :
    (q : ℝ) * maximalError X H q ≤ trivialConstant X := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hmax : maximalError X H q ≤ trivialConstant X / (q : ℝ) := by
    unfold maximalError
    apply Finset.sup'_le
    intro ha hmem
    have hbox : ha.1 ≤ H ∧ ha.2 < q := by
      rcases Finset.mem_insert.mp hmem with heq | hprod
      · simp [heq, hq]
      · have hm := Finset.mem_product.mp hprod
        exact ⟨(Finset.mem_Icc.mp hm.1).2, Finset.mem_range.mp hm.2⟩
    apply (le_div_iff₀ hqR).2
    unfold reducedError
    split_ifs with hc
    · have hb := progressionError_trivial X q ha.2 ha.1 hX hq hqX hbox.2 (hbox.1.trans hH)
      dsimp [trivialConstant] at hb ⊢
      nlinarith
    · simp only [zero_mul]
      exact trivialConstant_nonneg X
  have hh := (le_div_iff₀ hqR).mp hmax
  nlinarith

/-- Full finite GPY prime-moment error bound, in terms of the explicit total
maximal progression error.  BV is needed to bound the final sum. -/
theorem gpy_prime_error_sq_le_explicit (X H R ell h : ℕ) (S : Finset ℕ)
    (hX : 1 ≤ X) (hH : H ≤ X) (hh : h ≤ H) (hR : R ^ 2 ≤ X) :
    ((∑ n ∈ Finset.Ioc X (2 * X),
        Detector.theta (n + h) * (Detector.truncated R ell S n) ^ 2) -
      (∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        (gpyCoefficient R ell S d * gpyCoefficient R ell S e) *
          rootMain X (Nat.lcm d e) h S)) ^ 2 ≤
      ((Real.log (R : ℝ) ^ (S.card + ell)) ^ 4 *
        (1 + Real.log ((R ^ 2 : ℕ) : ℝ)) ^ ((3 * S.card) ^ 2)) *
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
  have herr := gpy_prime_error_sq_le X R ell h S (maximalError X H) (trivialConstant X)
    hR hE hEnonneg htrivial
  have hfactor := gpy_lcmWeight_sq_harmonic_le R ell h (R ^ 2) S
  have hsum : 0 ≤ ∑ q ∈ Finset.Icc 1 (R ^ 2), maximalError X H q :=
    Finset.sum_nonneg hEnonneg
  exact herr.trans (mul_le_mul_of_nonneg_right hfactor
    (mul_nonneg (trivialConstant_nonneg X) hsum))

#print axioms trivialConstant_nonneg
#print axioms maximalError_nonneg
#print axioms progressionError_le_maximal
#print axioms maximalError_trivial
#print axioms gpy_prime_error_sq_le_explicit

end GPY.MaximalError
