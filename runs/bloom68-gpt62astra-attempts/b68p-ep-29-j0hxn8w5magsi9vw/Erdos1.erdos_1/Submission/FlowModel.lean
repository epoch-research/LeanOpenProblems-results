import Mathlib

/-!
# Interfaces for a binary split-flow construction

Internal nodes have indices `0,...,k-1`; `k` is success and `k+1` failure.
The left child of node `i` is `i+1`, and the right child skips at least one
index. The function `p` is the success probability under fair decisions.
The position `x` changes by opposite steps on the two edges, except that
we do not constrain the position on a failure edge.
-/
namespace SplitFlow

structure Program (g : ℕ) where
  k : ℕ
  pos : 0 < k
  R : ℕ → ℕ
  skip : ∀ i < k, i+2 ≤ R i
  right_le : ∀ i < k, R i ≤ k+1
  p : ℕ → ℚ
  p_end : p k = 1
  p_fail : p (k+1) = 0
  p_step : ∀ i < k, 2 * p i = p (i+1) + p (R i)
  p_bounds : ∀ i ≤ k+1, 0 ≤ p i ∧ p i ≤ 1
  p_lo : (1/8 : ℚ) ≤ p 0
  p_hi : p 0 ≤ 1/2
  x : ℕ → ℤ
  x_start : x 0 = 0
  x_end : x k = g
  step_bound : ∀ i < k, |x (i+1) - x i| ≤ 1
  step_right : ∀ i < k, R i ≠ k+1 → x (R i) = x i - (x (i+1) - x i)

/-- Potentials scaled by `2^k` and the signed half-difference of the child
potentials. The exact dyadic valuations make integer flow recovery possible. -/
structure IntData {g : ℕ} (D : Program g) where
  H : ℕ → ℤ
  w : ℕ → ℤ
  H_end : H D.k = 2^D.k
  H_fail : H (D.k+1) = 0
  left_eq : ∀ i < D.k, H (i+1) = H i + w i
  right_eq : ∀ i < D.k, H (D.R i) = H i - w i
  H_odd : ∀ i ≤ D.k, ∃ z : ℤ, H i = (2:ℤ)^i * (2*z+1)
  w_odd : ∀ i < D.k, ∃ z : ℤ, w i = (2:ℤ)^i * (2*z+1)

/-- A block that can be adjoined to any row of total absolute weight ≤ `b`.
Its modulus saves a fixed fraction compared with the number of binary words. -/
structure Block (b : ℕ) where
  k : ℕ
  q : ℕ
  q_pos : 0 < q
  saving : 8 * q ≤ 7 * 2^k
  w : Fin k → ℤ
  bound : ∀ i, |w i| ≤ 2*(q:ℤ)
  gap : ∀ (e : Fin k → ℤ) (t : ℤ), (∀ i, |e i| ≤ 1) →
    (∑ i, e i * w i) = (q:ℤ)*t → |t| ≤ (b:ℤ) → ∀ i, e i = 0

end SplitFlow
