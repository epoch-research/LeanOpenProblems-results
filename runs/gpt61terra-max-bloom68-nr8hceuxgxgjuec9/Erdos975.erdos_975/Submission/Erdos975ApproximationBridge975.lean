import Mathlib

/-!
# A free-constant bridge from convergent positive truncations

This module is independent of `Submission.Spec`.  It proves a general
completeness principle for eventually accurate approximations and a real,
positive-tail specialization.  It does not establish the analytic tail
bound or the convergence of any polynomial divisor mean.
-/

open Filter
open scoped Topology

namespace Erdos975ApproximationBridge975

variable {ι : Type*} [Nonempty ι] [SemilatticeSup ι]
variable {M : Type*} [MetricSpace M] [CompleteSpace M]

/-- Arbitrarily accurate eventual approximations by functions with limits
    give a limit, without prescribing any value. -/
theorem convergence_of_eventual_approximants
    (A : ι → M) (B : ℕ → ι → M)
    (hB : ∀ n, ∃ c : M, Tendsto (B n) atTop (𝓝 c))
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, ∀ᶠ x in atTop, dist (A x) (B n x) < ε) :
    ∃ c : M, Tendsto A atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := happrox (ε / 4) (by positivity)
  obtain ⟨c, hc⟩ := hB n
  have hclose : ∀ᶠ x in atTop, dist (B n x) c < ε / 4 :=
    (Metric.tendsto_nhds.mp hc) (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hn.and hclose)
  refine ⟨N, ?_⟩
  intro x hx y hy
  obtain ⟨hx₁, hx₂⟩ := hN x hx
  obtain ⟨hy₁, hy₂⟩ := hN y hy
  have h₁ := dist_triangle (A x) (B n x) (A y)
  have h₂ := dist_triangle (B n x) c (A y)
  have h₃ := dist_triangle c (B n y) (A y)
  rw [dist_comm c (B n y), dist_comm (B n y) (A y)] at h₃
  linarith

/-- A quantitative tail tending to zero in the cutoff and an eventual
    error tending to zero in the input are sufficient for convergence. -/
theorem convergence_of_vanishing_tail
    (A : ι → M) (B : ℕ → ι → M) (η : ℕ → ℝ) (r : ι → ℝ)
    (hB : ∀ n, ∃ c : M, Tendsto (B n) atTop (𝓝 c))
    (hη : Tendsto η atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0))
    (hbound : ∀ n, ∀ᶠ x in atTop, dist (A x) (B n x) ≤ η n + r x) :
    ∃ c : M, Tendsto A atTop (𝓝 c) := by
  apply convergence_of_eventual_approximants A B hB
  intro ε hε
  have hn : ∀ᶠ n in atTop, η n < ε / 2 :=
    hη.eventually_lt_const (by positivity)
  obtain ⟨n, hn⟩ := hn.exists
  refine ⟨n, ?_⟩
  have hx : ∀ᶠ x in atTop, r x < ε / 2 :=
    hr.eventually_lt_const (by positivity)
  filter_upwards [hbound n, hx] with x hb hx
  linarith

/-- Real nonnegative truncation error version of the preceding bridge. -/
theorem convergence_of_positive_tail
    (A : ι → ℝ) (B : ℕ → ι → ℝ) (η : ℕ → ℝ) (r : ι → ℝ)
    (hB : ∀ n, ∃ c : ℝ, Tendsto (B n) atTop (𝓝 c))
    (hη : Tendsto η atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0))
    (hbound : ∀ n, ∀ᶠ x in atTop,
      0 ≤ A x - B n x ∧ A x - B n x ≤ η n + r x) :
    ∃ c : ℝ, Tendsto A atTop (𝓝 c) := by
  apply convergence_of_vanishing_tail A B η r hB hη hr
  intro n
  filter_upwards [hbound n] with x hx
  rw [Real.dist_eq, abs_of_nonneg hx.1]
  exact hx.2

/-- A positive eventual lower bound makes the unspecified limit positive. -/
theorem positive_convergence_of_positive_tail
    (A : ι → ℝ) (B : ℕ → ι → ℝ) (η : ℕ → ℝ) (r : ι → ℝ) (κ : ℝ)
    (hκ : 0 < κ)
    (hB : ∀ n, ∃ c : ℝ, Tendsto (B n) atTop (𝓝 c))
    (hη : Tendsto η atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0))
    (hbound : ∀ n, ∀ᶠ x in atTop,
      0 ≤ A x - B n x ∧ A x - B n x ≤ η n + r x)
    (hlower : ∀ᶠ x in atTop, κ ≤ A x) :
    ∃ c : ℝ, 0 < c ∧ Tendsto A atTop (𝓝 c) := by
  obtain ⟨c, hc⟩ := convergence_of_positive_tail A B η r hB hη hr hbound
  have hcκ : κ ≤ c := ge_of_tendsto hc hlower
  exact ⟨c, lt_of_lt_of_le hκ hcκ, hc⟩

/-- A version directly suited to nonnegative power-base decompositions:
    convergence of every fixed-base term and a uniform vanishing tail imply
    a positive limit for the full normalized sum.  The cutoff sequence may
    be chosen freely; no limiting constant or Euler product is prescribed. -/
theorem positive_convergence_of_fixed_base_limits
    (A : ι → ℝ) (C : ℕ → ι → ℝ) (T : ℕ → ℕ)
    (η : ℕ → ℝ) (r : ι → ℝ) (κ : ℝ)
    (hκ : 0 < κ)
    (hC : ∀ b, ∃ c : ℝ, Tendsto (C b) atTop (𝓝 c))
    (hη : Tendsto η atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0))
    (hbound : ∀ j, ∀ᶠ x in atTop,
      0 ≤ A x - ∑ b ∈ Finset.Icc 1 (T j), C b x ∧
      A x - ∑ b ∈ Finset.Icc 1 (T j), C b x ≤ η j + r x)
    (hlower : ∀ᶠ x in atTop, κ ≤ A x) :
    ∃ c : ℝ, 0 < c ∧ Tendsto A atTop (𝓝 c) := by
  classical
  choose c hc using hC
  have hheads : ∀ j, ∃ v : ℝ,
      Tendsto (fun x => ∑ b ∈ Finset.Icc 1 (T j), C b x) atTop (𝓝 v) := by
    intro j
    refine ⟨∑ b ∈ Finset.Icc 1 (T j), c b, ?_⟩
    exact tendsto_finsetSum _ (fun b _ => hc b)
  exact positive_convergence_of_positive_tail A
    (fun j x => ∑ b ∈ Finset.Icc 1 (T j), C b x) η r κ hκ
    hheads hη hr hbound hlower

#print axioms positive_convergence_of_fixed_base_limits


#print axioms convergence_of_eventual_approximants
#print axioms convergence_of_vanishing_tail
#print axioms convergence_of_positive_tail
#print axioms positive_convergence_of_positive_tail

end Erdos975ApproximationBridge975
