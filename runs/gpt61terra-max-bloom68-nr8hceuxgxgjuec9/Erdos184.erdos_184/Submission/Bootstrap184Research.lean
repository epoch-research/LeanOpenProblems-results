import Mathlib

/-!
# Arithmetic checks for the 184 bootstrap note

These statements are independent of `Submission.Spec`.  They kernel-check
three numerical steps used in `Bootstrap184Research.md`: the
cycle/singleton counting inequality, the joint degree/parity inequality,
and the contradiction between an at-most-linear envelope and nondecreasing
unbounded additive gains. They do not formalize graph products, the
CFS/GGKO inputs, or Erdős 184.
-/

namespace Bootstrap184Research

/-- If `p` odd vertices require `2*s ≥ p` singleton incidences, and `c`
cycles of length at most `n` plus `s` singleton edges cover `m` edges, this
is the corresponding capacity inequality. -/
theorem singleton_cycle_capacity
    (n m p s c : ℝ) (hn : 1 ≤ n) (hp : p ≤ 2 * s)
    (hm : m ≤ n * c + s) :
    2 * m + (n - 1) * p ≤ 2 * n * (s + c) := by
  have hn' : 0 ≤ n - 1 := by linarith
  have hp' : 0 ≤ 2 * s - p := by linarith
  have hprod : 0 ≤ (n - 1) * (2 * s - p) := mul_nonneg hn' hp'
  nlinarith [hprod]

/-- If `q` odd vertices distinct from a fixed vertex require singleton
incidences and `sv` singles meet the fixed vertex, their combined demand
is `q ≤ 2*s-sv`. Cycles and those singles supply degree at most
`2*c+sv` at that vertex. -/
theorem degree_singleton_capacity
    (d q s sv c : ℝ) (hparity : q ≤ 2 * s - sv)
    (hdegree : d ≤ 2 * c + sv) :
    d + q ≤ 2 * (s + c) := by
  linarith

/-- Unbounded, nondecreasing additive gains cannot coexist with a linear
upper envelope.  The graph-theoretic iteration in the note supplies such a
sequence if its proposed amplification hypothesis holds. -/
theorem no_unbounded_gains_below_linear_envelope
    (r gain : ℕ → ℝ) (A B : ℝ)
    (upper : ∀ t, r t ≤ A + B * (t : ℝ))
    (step : ∀ t, r t + gain t ≤ r (t + 1))
    (gain_mono : Monotone gain)
    (gain_unbounded : ∀ M : ℝ, ∃ t, M < gain t) : False := by
  obtain ⟨t₀, ht₀⟩ := gain_unbounded (B + 1)
  have hlower : ∀ k : ℕ, r t₀ + (B + 1) * (k : ℝ) ≤ r (t₀ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hg : B + 1 ≤ gain (t₀ + k) := by
        have hh := gain_mono (Nat.le_add_right t₀ k)
        linarith
      have hs := step (t₀ + k)
      push_cast
      simpa only [Nat.add_succ] using (by nlinarith :
        r t₀ + (B + 1) * ((k : ℝ) + 1) ≤ r ((t₀ + k) + 1))
  obtain ⟨k, hk⟩ := exists_nat_gt (A + B * (t₀ : ℝ) - r t₀)
  have hu := upper (t₀ + k)
  have hl := hlower k
  push_cast at hu
  nlinarith

#print axioms singleton_cycle_capacity
#print axioms degree_singleton_capacity
#print axioms no_unbounded_gains_below_linear_envelope

end Bootstrap184Research
