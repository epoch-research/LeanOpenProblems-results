import Submission.PathMoments

/-! Multiplicative interpolation of positive log-convex sequences of natural numbers,
with endpoint bounds for the trace moments of a symmetric matrix. -/

namespace Erdos571.Theta

section Sequence

variable (m : ℕ → ℕ) (hm : ∀ i, 0 < m i)
    (hc : ∀ i, m (i + 1) ^ 2 ≤ m i * m (i + 2))

include hm hc

/-- A log-convex sequence lies below the geometric interpolation of its endpoints.
The inequality is written using only natural-number powers and no division. -/
lemma moment_interpolation {j s : ℕ} (hjs : j ≤ s) :
    m j ^ s ≤ m 0 ^ (s - j) * m s ^ j := by
  -- Every one of the first `i` successive ratios is at most the ratio at `b`.
  have hprefix (b i : ℕ) (hi : i ≤ b) :
      m i * m b ^ i ≤ m 0 * m (b + 1) ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hib : i ≤ b := Nat.le_of_succ_le hi
      calc
        m (i + 1) * m b ^ (i + 1) = (m (i + 1) * m b) * m b ^ i := by
          rw [pow_succ]; ac_rfl
        _ ≤ (m i * m (b + 1)) * m b ^ i :=
          Nat.mul_le_mul_right _ (ratios_mono m hm hc hib)
        _ = (m i * m b ^ i) * m (b + 1) := by ac_rfl
        _ ≤ (m 0 * m (b + 1) ^ i) * m (b + 1) := Nat.mul_le_mul_right _ (ih hib)
        _ = m 0 * m (b + 1) ^ (i + 1) := by rw [pow_succ, mul_assoc]
  induction s, hjs using Nat.le_induction with
  | base => simp
  | succ s hjs ih =>
    calc
      m j ^ (s + 1) = m j ^ s * m j := pow_succ _ _
      _ ≤ (m 0 ^ (s - j) * m s ^ j) * m j := Nat.mul_le_mul_right _ ih
      _ = m 0 ^ (s - j) * (m j * m s ^ j) := by ac_rfl
      _ ≤ m 0 ^ (s - j) * (m 0 * m (s + 1) ^ j) :=
        Nat.mul_le_mul_left _ (hprefix s j hjs)
      _ = m 0 ^ (s + 1 - j) * m (s + 1) ^ j := by
        rw [show s + 1 - j = s - j + 1 by omega, pow_succ, mul_assoc]

/-- If a geometric majorant bounds the two endpoints, it bounds the whole interval. -/
lemma moment_endpoint_cap {n L s : ℕ} (h0 : m 0 ≤ n) (hbound : m s ≤ n * L ^ s)
    (j : ℕ) (hjs : j ≤ s) : m j ≤ n * L ^ j := by
  by_cases hs : s = 0
  · simpa [show j = 0 by omega] using h0
  apply (Nat.pow_le_pow_iff_left hs).mp
  calc
    m j ^ s ≤ m 0 ^ (s - j) * m s ^ j := moment_interpolation m hm hc hjs
    _ ≤ n ^ (s - j) * (n * L ^ s) ^ j :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h0 _) (Nat.pow_le_pow_left hbound _)
    _ = (n * L ^ j) ^ s := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hjs, mul_pow,
        ← pow_mul, ← pow_mul, Nat.mul_comm s j]

/-- In particular, a geometric cap starting at `m 0` only needs to be checked at `s`. -/
lemma moment_cap_of_endpoint {s L : ℕ} (hbound : m s ≤ m 0 * L ^ s) :
    ∀ j ≤ s, m j ≤ m 0 * L ^ j :=
  moment_endpoint_cap m hm hc le_rfl hbound

/-- Absorb the endpoint prefactor `C` into the base of the geometric cap.
No assumption on `C` or `D` is needed. -/
lemma moment_scaled_cap {n C D s : ℕ} (h0 : m 0 ≤ n) (hs : 0 < s)
    (hbound : m s ≤ C * n * D ^ s) : ∀ j ≤ s, m j ≤ n * (C * D) ^ j := by
  apply moment_endpoint_cap m hm hc h0
  calc
    m s ≤ C * n * D ^ s := hbound
    _ = n * (C * D ^ s) := by ac_rfl
    _ ≤ n * (C ^ s * D ^ s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_pow hs))
    _ = n * (C * D) ^ s := by rw [mul_pow]

end Sequence

section Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℕ) (hA : A.IsSymm) (hpos : ∀ u, 0 < moment A u 1)

include hA hpos

lemma mass_interpolation {j s : ℕ} (hjs : j ≤ s) :
    mass A j ^ s ≤ Fintype.card V ^ (s - j) * mass A s ^ j := by
  simpa only [mass_zero] using moment_interpolation (mass A) (mass_pos A hpos) (mass_convex A hA) hjs

lemma mass_endpoint_cap {s L : ℕ} (hbound : mass A s ≤ Fintype.card V * L ^ s) :
    ∀ j ≤ s, mass A j ≤ Fintype.card V * L ^ j :=
  moment_endpoint_cap (mass A) (mass_pos A hpos) (mass_convex A hA) (mass_zero A).le hbound

lemma mass_scaled_cap {s C D : ℕ} (hs : 0 < s) (hbound : mass A s ≤ C * Fintype.card V * D ^ s) :
    ∀ j ≤ s, mass A j ≤ Fintype.card V * (C * D) ^ j :=
  moment_scaled_cap (mass A) (mass_pos A hpos) (mass_convex A hA) (mass_zero A).le hs hbound

end Matrix

end Erdos571.Theta
