import FormalConjecturesUtil

/-! # Geometry of one sampled torus progression -/

namespace Torus138

/-- Lift of a sample point to the standard box. -/
noncomputable def trX {D k : ℕ} (u β : Fin D → ℝ) (t : Fin k) (i : Fin D) : ℝ :=
  Int.fract (u i + (t.val : ℝ) * β i)

/-- The coarse cell index of a sample point. -/
noncomputable def trM {D k : ℕ} (Q : ℕ) (u β : Fin D → ℝ) (t : Fin k) (i : Fin D) : ℤ :=
  ⌊(Q : ℝ) * trX u β t i⌋

/-- Lift after multiplying the phase by `q`. -/
noncomputable def trY {D k : ℕ} (q : ℕ) (u β : Fin D → ℝ) (t : Fin k) (i : Fin D) : ℝ :=
  Int.fract ((q : ℝ) * trX u β t i)

/-- Quantised squared norm of a lifted vector. -/
noncomputable def quadBin {D : ℕ} (e : ℝ) (v : Fin D → ℝ) : ℤ := ⌊(∑ i, v i ^ 2) / e⌋

/-- A certificate for the near-rational slope of a track with a repeated coarse cell. -/
structure GapCert {D k : ℕ} (Q : ℕ) (u β : Fin D → ℝ) where
  h : ℕ
  h_pos : 0 < h
  h_lt : h < k
  z : Fin D → ℤ
  z_nonneg : ∀ i, 0 ≤ z i
  z_le : ∀ i, z i ≤ (h : ℤ)
  approx : ∀ i, |(h : ℝ) * β i - (z i : ℝ)| < 1 / (Q : ℝ)
  spaced : ∀ s t : Fin k, s < t → trM Q u β s = trM Q u β t → h ≤ t.val - s.val
  affineX : ∀ s t : Fin k, trM Q u β s = trM Q u β t → ∀ i,
    trX u β t i - trX u β s i = ((t.val : ℝ) - (s.val : ℝ)) * (β i - (z i : ℝ) / h)

end Torus138
