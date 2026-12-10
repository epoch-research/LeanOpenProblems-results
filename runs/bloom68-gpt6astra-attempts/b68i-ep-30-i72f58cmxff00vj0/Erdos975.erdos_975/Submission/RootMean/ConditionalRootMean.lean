import Submission.RootMean.RootCount
import Submission.RootMean.IdealMean
import Submission.RootMean.LogMean

/-!
A precise sufficient input for the general polynomial-root means.
This file proves the analytic implication, not the existence of the required
polynomial-dependent Dirichlet-convolution factor.
-/

open Filter Finset Asymptotics Polynomial
open scoped Topology

namespace RootMean975

noncomputable def rhoReal (f : ℤ[X]) : ArithmeticFunction ℝ :=
  (rhoArithmetic f : ArithmeticFunction ℝ)

lemma rhoReal_apply (f : ℤ[X]) {d : ℕ} (hd : d ≠ 0) :
    rhoReal f d = (rho f d : ℝ) := by
  simp [rhoReal, ArithmeticFunction.natCoe_apply, hd]

lemma partialSum_rhoReal (f : ℤ[X]) (x : ℝ) :
    partialSum (rhoReal f) x = ∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ) := by
  rw [partialSum, show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from Finset.Icc_succ_left_eq_Ioc _ _]
  exact sum_congr rfl fun d hd => rhoReal_apply f (mem_Ioc.mp hd).1.ne'

lemma partialSum_harmonicWeight_rhoReal (f : ℤ[X]) (x : ℝ) :
    partialSum (harmonicWeight (rhoReal f)) x =
      ∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ) / (d : ℝ) := by
  rw [partialSum, show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from Finset.Icc_succ_left_eq_Ioc _ _]
  apply sum_congr rfl
  intro d hd
  rw [harmonicWeight_apply, rhoReal_apply f (mem_Ioc.mp hd).1.ne']

/-- The two estimates needed for the small-divisor input, with real cutoffs. -/
def RootMeanInput (f : ℤ[X]) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧
    (fun x : ℝ => ∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ)) =O[atTop] (fun x : ℝ => x) ∧
    Tendsto (fun x : ℝ =>
      (∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ) / (d : ℝ)) / Real.log x) atTop (𝓝 κ)

/-- A fully proved analytic interface. The three unproved arithmetic obligations for an
irreducible nonconstant `f` are exposed as `hconv`, `hsum`, and `hpositive`.
There are no signature restrictions on `K`, and no monicity restriction on `f`. -/
theorem rootMeanInput_of_ideal_convolution (f : ℤ[X])
    (K : Type*) [Field K] [NumberField K] (h : ArithmeticFunction ℝ)
    (hconv : rhoReal f = h * idealCoeff K)
    (hsum : Summable (fun d : ℕ => ‖h d / (d : ℝ)‖))
    (hpositive : 0 < ∑' d : ℕ, h d / (d : ℝ)) : RootMeanInput f := by
  let κ : ℝ := NumberField.dedekindZeta_residue K * ∑' d : ℕ, h d / (d : ℝ)
  have hmean : Tendsto (fun x : ℝ => partialSum (rhoReal f) x / x) atTop (𝓝 κ) := by
    rw [hconv]
    exact ideal_convolution_mean K h hsum
  have hnat : Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, rhoReal f n) / N) atTop (𝓝 κ) := by
    have ht : Tendsto (fun N : ℕ => partialSum (rhoReal f) (N : ℝ) / (N : ℝ))
        atTop (𝓝 κ) := hmean.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [partialSum_nat] using ht
  refine ⟨κ, mul_pos (NumberField.dedekindZeta_residue_pos K) hpositive, ?_, ?_⟩
  · have hO : (fun x : ℝ => partialSum (rhoReal f) x) =O[atTop] (fun x : ℝ => x) := by
      apply isBigO_of_div_tendsto_nhds (c := κ) ?_ hmean
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact fun hz => (hx.ne' hz).elim
    simpa only [partialSum_rhoReal] using hO
  · simpa only [partialSum_harmonicWeight_rhoReal] using logarithmic_mean (rhoReal f) hnat

/-- The same hypotheses actually give the stronger unweighted linear asymptotic. -/
theorem root_linear_mean_of_ideal_convolution (f : ℤ[X])
    (K : Type*) [Field K] [NumberField K] (h : ArithmeticFunction ℝ)
    (hconv : rhoReal f = h * idealCoeff K)
    (hsum : Summable (fun d : ℕ => ‖h d / (d : ℝ)‖)) :
    Tendsto (fun x : ℝ => (∑ d ∈ Icc 1 ⌊x⌋₊, (rho f d : ℝ)) / x) atTop
      (𝓝 (NumberField.dedekindZeta_residue K * ∑' d : ℕ, h d / (d : ℝ))) := by
  simp only [← partialSum_rhoReal, hconv]
  exact ideal_convolution_mean K h hsum

end RootMean975
