import Mathlib

/-!
# Potential for adaptive cycle deletions

This file kernel-checks the elementary numerical inequality used in
`DenseCore184Research.md`.  It does not formalize, assume, or prove the
Erdős–Gallai conjecture, nor does it change `Submission/Spec.lean`.
-/

namespace DenseCore184Research

/-- The potential of a simple graph with `n` vertices and `m` edges, when `n > 0`. -/
noncomputable def potential (n m : ℝ) : ℝ := (n - 1) / 2 + m / n

/-- Removing a vertex cannot increase the potential, provided `n ≥ 2`,
`d ≥ 0`, and `2m ≤ n(n-1)`.  Here `d` is the number of deleted edges. -/
theorem potential_vertex_delete
    (n m d : ℝ) (hn : 2 ≤ n) (hd : 0 ≤ d)
    (hm : 2 * m ≤ n * (n - 1)) :
    potential (n - 1) (m - d) ≤ potential n m := by
  unfold potential
  have hn0 : 0 < n := by linarith
  have hn10 : 0 < n - 1 := by linarith
  have hden : 0 < n * (n - 1) := mul_pos hn0 hn10
  have hnum : 2 * (m - n * d) ≤ n * (n - 1) := by
    have hnd : 0 ≤ n * d := mul_nonneg (le_of_lt hn0) hd
    linarith
  have hfrac : (m - n * d) / (n * (n - 1)) ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hden).2
    nlinarith [hnum]
  have hid : (n - 2) / 2 + (m - d) / (n - 1) -
      ((n - 1) / 2 + m / n) =
      -1 / 2 + (m - n * d) / (n * (n - 1)) := by
    field_simp; ring
  linarith

/-- Deleting edges at a fixed positive vertex count changes potential exactly
by the number of removed edges divided by `n`. -/
theorem potential_edge_delete (n m ℓ : ℝ) :
    potential n (m - ℓ) = potential n m - ℓ / n := by
  unfold potential
  ring


/-- Graph potentials are nonnegative when their vertex and edge counts are. -/
theorem potential_nonnegative (n m : ℝ) (hn : 1 ≤ n) (hm : 0 ≤ m) :
    0 ≤ potential n m := by
  unfold potential
  have hfrac : 0 ≤ m / n := div_nonneg hm (by linarith)
  linarith

/-- Removing a cycle of length at least a `lam` fraction of the current
vertex count decreases the potential by at least `lam`. -/
theorem potential_long_cycle (n m len lam : ℝ) (hn : 0 < n)
    (hlen : lam * n ≤ len) :
    potential n (m - len) + lam ≤ potential n m := by
  have hcost : lam ≤ len / n := (le_div_iff₀ hn).2 (by nlinarith [hlen])
  rw [potential_edge_delete]
  linarith

/-- At the initial graph, simple-graph edge counting bounds the potential. -/
theorem potential_initial_bound
    (n m : ℝ) (hn : 0 < n) (hm : 2 * m ≤ n * (n - 1)) :
    potential n m ≤ n - 1 := by
  unfold potential
  have hfrac : m / n ≤ (n - 1) / 2 := by
    apply (div_le_iff₀ hn).2
    nlinarith [hm]
  linarith

/-- A finite sequence of nonincreasing potentials pays all of its listed costs.
The costs may model long-cycle deletions and all other steps may have cost zero. -/
theorem telescoping_potential (N : ℕ) (P cost : ℕ → ℝ)
    (hstep : ∀ i < N, P (i + 1) + cost i ≤ P i) :
    P N + ∑ i ∈ Finset.range N, cost i ≤ P 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hprev : P N + ∑ i ∈ Finset.range N, cost i ≤ P 0 :=
        ih (by intro i hi; exact hstep i (by omega))
      have hlast : P (N + 1) + cost N ≤ P N := hstep N (by omega)
      rw [Finset.sum_range_succ]
      linarith

/-- Abstract large-cycle budget: each marked operation decreases potential by
at least `λ`, all other operations do not increase it, and the final potential
is nonnegative.  The sum is the number of marked operations, cast to `ℝ`. -/
theorem marked_steps_budget (N : ℕ) (P : ℕ → ℝ) (mark : ℕ → Bool)
    (lam B : ℝ) (hstart : P 0 ≤ B) (hlast : 0 ≤ P N)
    (hstep : ∀ i < N, P (i + 1) + (if mark i then lam else 0) ≤ P i) :
    lam * (∑ i ∈ Finset.range N, if mark i then (1 : ℝ) else 0) ≤ B := by
  have htel := telescoping_potential N P (fun i => if mark i then lam else 0) hstep
  have hsum : (∑ i ∈ Finset.range N, if mark i then lam else 0) =
      lam * (∑ i ∈ Finset.range N, if mark i then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    split <;> simp_all
  rw [hsum] at htel
  linarith

#print axioms potential_vertex_delete
#print axioms potential_edge_delete
#print axioms potential_nonnegative
#print axioms potential_long_cycle
#print axioms potential_initial_bound
#print axioms telescoping_potential
#print axioms marked_steps_budget

end DenseCore184Research
