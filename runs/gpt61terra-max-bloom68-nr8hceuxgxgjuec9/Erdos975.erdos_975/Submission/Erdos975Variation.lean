import FormalConjecturesUtil

/-!
# Variation bound for a moving congruence endpoint

This proves the elementary deterministic variation estimate used before the
moving-target Erdős–Turán inequality. It assumes no root equidistribution or
unproved asymptotic.
-/

open Finset

namespace Erdos975Variation

/-- One-step variation after division by an increasing positive modulus. -/
theorem endpoint_step_variation (q u v : ℝ) (hq : 0 < q) (hu : 0 ≤ u) (huv : u ≤ v) :
    |v / (q + 1) - u / q| ≤ (v - u) / (q + 1) + u / (q * (q + 1)) := by
  have hq1 : 0 < q + 1 := by linarith
  have hfirst : 0 ≤ (v - u) / (q + 1) := div_nonneg (sub_nonneg.mpr huv) hq1.le
  have hsecond : 0 ≤ u / (q * (q + 1)) := div_nonneg hu (mul_nonneg hq.le hq1.le)
  have heq : v / (q + 1) - u / q = (v - u) / (q + 1) - u / (q * (q + 1)) := by
    field_simp
    ring
  rw [heq]
  calc
    _ ≤ |(v - u) / (q + 1)| + |u / (q * (q + 1))| := by
      simpa using abs_sub_le ((v - u) / (q + 1)) 0 (u / (q * (q + 1)))
    _ = _ := by rw [abs_of_nonneg hfirst, abs_of_nonneg hsecond]

/-- An increasing endpoint bounded by `X`, divided by moduli at least `Q`,
has total real variation at most `2X/Q`, uniformly in its length. -/
theorem moving_endpoint_total_variation (u : ℕ → ℝ) (Q N : ℕ) (X : ℝ)
    (hQ : 0 < Q) (hX : 0 ≤ X)
    (hu : ∀ j, j ≤ N → 0 ≤ u j ∧ u j ≤ X)
    (hmono : ∀ j, j < N → u j ≤ u (j + 1)) :
    (∑ j ∈ range N, |u (j + 1) / ((Q : ℝ) + j + 1) -
       u j / ((Q : ℝ) + j)|) ≤ 2 * X / Q := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hpoint (j : ℕ) (hj : j < N) :
      |u (j + 1) / ((Q : ℝ) + j + 1) - u j / ((Q : ℝ) + j)| ≤
        (u (j + 1) - u j) / Q +
          X * (1 / ((Q : ℝ) + j) - 1 / ((Q : ℝ) + j + 1)) := by
    have hq : (0 : ℝ) < (Q : ℝ) + j := by positivity
    have hq1 : (0 : ℝ) < (Q : ℝ) + j + 1 := by positivity
    have hstep := endpoint_step_variation ((Q : ℝ) + j) (u j) (u (j + 1)) hq
      (hu j (Nat.le_of_lt hj)).1 (hmono j hj)
    have hinc : 0 ≤ u (j + 1) - u j := sub_nonneg.mpr (hmono j hj)
    have hden : (Q : ℝ) ≤ (Q : ℝ) + j + 1 := by
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hfirst : (u (j + 1) - u j) / ((Q : ℝ) + j + 1) ≤
        (u (j + 1) - u j) / Q := div_le_div_of_nonneg_left hinc hQpos hden
    have hsecond : u j / (((Q : ℝ) + j) * ((Q : ℝ) + j + 1)) ≤
        X / (((Q : ℝ) + j) * ((Q : ℝ) + j + 1)) :=
      div_le_div_of_nonneg_right (hu j (Nat.le_of_lt hj)).2 (mul_nonneg hq.le hq1.le)
    have heq : X / (((Q : ℝ) + j) * ((Q : ℝ) + j + 1)) =
        X * (1 / ((Q : ℝ) + j) - 1 / ((Q : ℝ) + j + 1)) := by
      field_simp
      ring
    rw [heq] at hsecond
    linarith
  have hsum : (∑ j ∈ range N,
        ((u (j + 1) - u j) / (Q : ℝ) +
          X * (1 / ((Q : ℝ) + j) - 1 / ((Q : ℝ) + j + 1)))) =
      (u N - u 0) / Q + X * (1 / Q - 1 / ((Q : ℝ) + N)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_range_sub]
    have htel := Finset.sum_range_sub' (fun j : ℕ ↦ 1 / ((Q : ℝ) + j)) N
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at htel
    rw [htel]
  calc
    _ ≤ ∑ j ∈ range N,
        ((u (j + 1) - u j) / (Q : ℝ) +
          X * (1 / ((Q : ℝ) + j) - 1 / ((Q : ℝ) + j + 1))) := by
      apply Finset.sum_le_sum
      intro j hj
      exact hpoint j (Finset.mem_range.mp hj)
    _ = (u N - u 0) / Q + X * (1 / Q - 1 / ((Q : ℝ) + N)) := hsum
    _ ≤ 2 * X / Q := by
      have hfirst : (u N - u 0) / (Q : ℝ) ≤ X / Q := by
        apply div_le_div_of_nonneg_right _ hQpos.le
        have hN := hu N le_rfl
        have h0 := hu 0 (Nat.zero_le N)
        linarith
      have hsecond : 0 ≤ X * (1 / ((Q : ℝ) + N)) := by positivity
      simp only [div_eq_mul_inv] at *
      nlinarith

#print axioms endpoint_step_variation
#print axioms moving_endpoint_total_variation

end Erdos975Variation
