import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Summing the two endpoint errors over dyadic slabs

For `M = 2^h * P`, the errors `√(P/M)` and `√(M/R)` decay geometrically
from opposite ends of a stage. Their combined sum costs at most `8`, even if
only a finite selection of the admissible slabs is used.
-/

namespace Erdos66.Slab7

open Finset

/-- The endpoint error for the slab with left endpoint `M = 2^h * P`. -/
noncomputable def bracket (P R : ℝ) (h : ℕ) : ℝ :=
  Real.sqrt (P / (2 ^ h * P)) + Real.sqrt (2 ^ h * P / R)

private theorem sqrt_ratio_le {x y : ℝ} (k : ℕ) (hy : 0 < y) (hxy : 2 ^ k * x ≤ y) :
    Real.sqrt (x / y) ≤ (3 / 4 : ℝ) ^ k := by
  apply (Real.sqrt_le_left (by positivity)).2
  calc
    x / y ≤ (1 / 2 : ℝ) ^ k := by
      rw [div_pow, one_pow, div_le_div_iff₀ hy (by positivity), one_mul, mul_comm x]
      exact hxy
    _ ≤ ((3 / 4 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k

private theorem sum_geometric_le_four (n : ℕ) :
    (∑ h ∈ range n, (3 / 4 : ℝ) ^ h) ≤ 4 := by
  have heq := mul_geom_sum (3 / 4 : ℝ) n
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) n]

/-- All dyadic slabs through `d`, assuming the last left endpoint is at most `R`. -/
theorem sum_bracket_range_le {P R : ℝ} (hP : 0 < P) {d : ℕ} (hd : 2 ^ d * P ≤ R) :
    (∑ h ∈ range (d + 1), bracket P R h) ≤ 8 := by
  have hR : 0 < R := lt_of_lt_of_le (by positivity : 0 < 2 ^ d * P) hd
  have hreflect : (∑ h ∈ range (d + 1), (3 / 4 : ℝ) ^ (d - h)) =
      ∑ h ∈ range (d + 1), (3 / 4 : ℝ) ^ h := by
    simpa using sum_range_reflect (fun h ↦ (3 / 4 : ℝ) ^ h) (d + 1)
  calc
    (∑ h ∈ range (d + 1), bracket P R h) ≤
        ∑ h ∈ range (d + 1), ((3 / 4 : ℝ) ^ h + (3 / 4 : ℝ) ^ (d - h)) := by
      apply sum_le_sum
      intro h hh
      have hle : h ≤ d := Nat.le_of_lt_succ (mem_range.mp hh)
      apply add_le_add (sqrt_ratio_le h (by positivity) le_rfl)
      apply sqrt_ratio_le (d - h) hR
      rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    _ = (∑ h ∈ range (d + 1), (3 / 4 : ℝ) ^ h) +
        ∑ h ∈ range (d + 1), (3 / 4 : ℝ) ^ h := by rw [sum_add_distrib, hreflect]
    _ ≤ 8 := by linarith [sum_geometric_le_four (d + 1)]

/-- A finite selection (e.g. a filtered range) needs no specified final exponent. -/
theorem sum_bracket_le {P R : ℝ} (hP : 0 < P) {s : Finset ℕ}
    (hs : ∀ h ∈ s, 2 ^ h * P ≤ R) : (∑ h ∈ s, bracket P R h) ≤ 8 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hsub : s ⊆ range (s.max' hne + 1) := fun h hh ↦
      mem_range.mpr (Nat.lt_succ_of_le (s.le_max' h hh))
    exact (sum_le_sum_of_subset_of_nonneg (f := bracket P R) hsub (fun _ _ _ ↦
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans
      (sum_bracket_range_le hP (hs _ (s.max'_mem hne)))

/-- Sum any pointwise slab bound on a finite set of admissible exponents. -/
theorem sum_le_eight_mul {P R C : ℝ} (hP : 0 < P) {s : Finset ℕ}
    (hs : ∀ h ∈ s, 2 ^ h * P ≤ R) (hC : 0 ≤ C) {f : ℕ → ℝ}
    (hf : ∀ h ∈ s, f h ≤ C * bracket P R h) : (∑ h ∈ s, f h) ≤ 8 * C := by
  calc
    (∑ h ∈ s, f h) ≤ ∑ h ∈ s, C * bracket P R h := sum_le_sum hf
    _ ≤ 8 * C := by
      rw [← mul_sum, mul_comm (8 : ℝ)]
      exact mul_le_mul_of_nonneg_left (sum_bracket_le hP hs) hC

/-- Prefix version of `sum_le_eight_mul`; only the last exponent needs checking. -/
theorem sum_range_le_eight_mul {P R C : ℝ} (hP : 0 < P) {d : ℕ} (hd : 2 ^ d * P ≤ R)
    (hC : 0 ≤ C) {f : ℕ → ℝ} (hf : ∀ h ∈ range (d + 1), f h ≤ C * bracket P R h) :
    (∑ h ∈ range (d + 1), f h) ≤ 8 * C := by
  apply sum_le_eight_mul hP ?_ hC hf
  intro h hh
  have hle : h ≤ d := Nat.le_of_lt_succ (mem_range.mp hh)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle) hP.le).trans hd

end Erdos66.Slab7
