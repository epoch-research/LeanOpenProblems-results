import Submission.QuadShift773

/-! # Geometry of a pair of split-phase atoms on the sampled rectangle

With dilations `(m,n)` on the first atom and `(n,m)` on the conjugated atom,
the phase difference is a quadratic in the original signed box coordinates.
-/

noncomputable section
namespace Erdos773.QuadRow
open SplitMajor SplitPhase
open scoped ComplexConjugate

/-- A full pair row, with each signed box normalized separately. -/
abbrev row (R V m n : ℕ) (c d : Coeff) : ℂ :=
  boxMean R (fun t => boxMean V (fun h =>
    c.atom ((m : ℤ)*t) ((n : ℤ)*h) * conj (d.atom ((n : ℤ)*t) ((m : ℤ)*h))))

/-- Coefficient of `t²`. -/
abbrev T (m n : ℕ) (c d : Coeff) : ℝ := c.C * (m : ℝ)^2 - d.C * (n : ℝ)^2

/-- Coefficient of `h²`. -/
abbrev W (m n : ℕ) (c d : Coeff) : ℝ := c.C * (n : ℝ)^2 - d.C * (m : ℝ)^2

/-- Coefficient of `t*h`. -/
abbrev X (m n : ℕ) (c d : Coeff) : ℝ := (c.D - d.D) * (m : ℝ) * (n : ℝ)

/-- Coefficient of `t`. -/
abbrev Y (m n : ℕ) (c d : Coeff) : ℝ := c.A * (m : ℝ) - d.A * (n : ℝ)

/-- Coefficient of `h`. -/
abbrev Z (m n : ℕ) (c d : Coeff) : ℝ := c.E * (n : ℝ) - d.E * (m : ℝ)

/-- Collecting the coefficients does not change the box or its normalization. -/
theorem row_eq_avg (R V m n : ℕ) (c d : Coeff) :
    row R V m n c d = QuadShift.avg R V (T m n c d) (W m n c d) (X m n c d)
      (Y m n c d) (Z m n c d) 0 := by
  unfold row QuadShift.avg
  apply boxMean_congr
  intro t _
  apply boxMean_congr
  intro h _
  rw [Coeff.atom, Coeff.atom, Circle.starRingEnd_addChar, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul]
  apply congrArg turn
  simp only [Coeff.eval, QuadShift.phase, T, W, X, Y, Z, Int.cast_mul, Int.cast_natCast]
  ring

/-- On the dyadic dilation range the sampled radius is between `L/2` (rounded down)
and `2*L`. When `3 ≤ L`, three times the rounded lower bound still reaches `L`. -/
theorem radius_bounds {M L m n : ℕ} (hM : 0 < M) (hL : 3 ≤ L)
    (hm : M ≤ m) (hm' : m ≤ 2*M) (hn : M ≤ n) (hn' : n ≤ 2*M) :
    L ≤ 3 * (2*M*(M*L)/(m*n)) ∧ 2*M*(M*L)/(m*n) ≤ 2*L := by
  have hmn : 0 < m*n := Nat.mul_pos (hM.trans_le hm) (hM.trans_le hn)
  have half : L/2 ≤ 2*M*(M*L)/(m*n) := by
    apply (Nat.le_div_iff_mul_le hmn).2
    calc
      L/2 * (m*n) ≤ L/2 * (2*M * (2*M)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hm' hn')
      _ = (2*M*M) * (2*(L/2)) := by ac_rfl
      _ ≤ (2*M*M) * L := Nat.mul_le_mul_left _ (Nat.mul_div_le L 2)
      _ = _ := by ac_rfl
  constructor
  · omega
  · apply Nat.div_le_of_le_mul
    calc
      2*M*(M*L) = (M*M)*(2*L) := by ac_rfl
      _ ≤ (m*n)*(2*L) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hm hn)

/-- Each pointwise product has unit norm, so its full row mean has norm at most one. -/
theorem norm_row_le_one (R V m n : ℕ) (c d : Coeff) : ‖row R V m n c d‖ ≤ 1 := by
  apply norm_boxMean_boxMean_le
  intro t _ h _
  simp

end Erdos773.QuadRow
end
