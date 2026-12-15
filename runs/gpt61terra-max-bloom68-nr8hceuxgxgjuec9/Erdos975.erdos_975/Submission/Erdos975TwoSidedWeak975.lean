import Submission.Erdos975WeakUpper975
import Submission.Erdos975LowDegreeFromRoots
import Submission.Erdos975MiddleExistenceReduction

/-!
# Unconditional lower and logarithmic-power upper bounds

Combining the all-degree positive congruence-root mean (through the checked
small-divisor and low-degree results) with the new Landreau sieve gives
`c*x*log x ≤ Erdos975Sum f x ≤ C*x*(log x)^K` eventually for each polynomial
in the specification.  This is weaker than the classical `K = 1` upper bound
and does not prove a normalized limit.
-/

open Polynomial Filter
open scoped Topology
namespace Erdos975TwoSidedWeak975

/-- A positive normalized limit implies a positive `x log x` lower bound. -/
lemma lower_of_normalized_limit (f : ℤ[X]) (c : ℝ) (hc : 0 < c)
    (h : Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum f x / (x * Real.log x))
      atTop (𝓝 c)) :
    ∃ a > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      a * x * Real.log x ≤ Erdos975.Erdos975Sum f x := by
  refine ⟨c / 2, by linarith, ?_⟩
  have hl : ∀ᶠ x : ℝ in atTop,
      c / 2 < Erdos975.Erdos975Sum f x / (x * Real.log x) :=
    h.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hl, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hden : 0 < x * Real.log x := by
    exact mul_pos (by linarith) (Real.log_pos (by linarith))
  have hb := (le_div_iff₀ hden).mp hx.le
  nlinarith

/-- The all-degree root mean and the already checked low-degree transfer give
a positive lower bound for every polynomial satisfying the specification. -/
theorem erdos975_lower_log (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∃ a > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      a * x * Real.log x ≤ Erdos975.Erdos975Sum f x := by
  by_cases hsmall : f.natDegree ≤ 2
  · obtain ⟨c, hc, hlim⟩ :=
      Erdos975LowDegreeFromRoots.erdos_975_degree_le_two f hfdeg hsmall hirr hpos
    exact lower_of_normalized_limit f c hc hlim
  · have hdeg : 3 ≤ f.natDegree := by omega
    let C := Erdos975MiddleExistenceReduction.rootMeanConstant f
    have hC : 0 < C :=
      (Erdos975MiddleExistenceReduction.rootMeanConstant_properties f hfdeg hirr).1
    have hb := Erdos975MiddleExistenceReduction.higher_degree_eventually_ge_real
      f hdeg hirr hpos C hC
    refine ⟨C, hC, ?_⟩
    filter_upwards [hb, eventually_ge_atTop (2 : ℝ)] with x hx hx2
    have hden : 0 < x * Real.log x :=
      mul_pos (by linarith) (Real.log_pos (by linarith))
    have hx' : C ≤ Erdos975.Erdos975Sum f x / (x * Real.log x) := by linarith
    have hh := (le_div_iff₀ hden).mp hx'
    nlinarith

/-- Combined unconditional bounds for the exact real-cutoff sum. -/
theorem erdos975_lower_and_weak_upper (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∃ K : ℕ, ∀ᶠ x : ℝ in atTop,
      a * x * Real.log x ≤ Erdos975.Erdos975Sum f x ∧
        Erdos975.Erdos975Sum f x ≤ A * x * (Real.log x) ^ K := by
  obtain ⟨a, ha, hlo⟩ := erdos975_lower_log f hfdeg hirr hpos
  obtain ⟨A, hA, K, hhi⟩ := Erdos975WeakUpper975.erdos975_upper_log_power f hfdeg hirr
  exact ⟨a, ha, A, hA, K, hlo.and hhi⟩

/-- A concrete family containing examples of every degree at least two,
including cubics and all higher degrees. -/
theorem selmer_two_sided_weak (d : ℕ) (hd : 2 ≤ d) :
    ∃ a > (0 : ℝ), ∃ A > (0 : ℝ), ∃ K : ℕ, ∀ᶠ x : ℝ in atTop,
      a * x * Real.log x ≤ Erdos975.Erdos975Sum (X ^ d - X - 1 : ℤ[X]) x ∧
        Erdos975.Erdos975Sum (X ^ d - X - 1 : ℤ[X]) x ≤ A * x * (Real.log x) ^ K := by
  obtain ⟨hdeg, hirr, hpos⟩ := Erdos975Diagnostic.selmer_admissible d hd
  exact erdos975_lower_and_weak_upper _ hdeg hirr hpos

#print axioms lower_of_normalized_limit
#print axioms erdos975_lower_log
#print axioms erdos975_lower_and_weak_upper
#print axioms selmer_two_sided_weak

end Erdos975TwoSidedWeak975
