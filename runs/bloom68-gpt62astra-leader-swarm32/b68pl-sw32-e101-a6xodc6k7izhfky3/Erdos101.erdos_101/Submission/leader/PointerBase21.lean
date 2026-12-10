import Mathlib

/-! Raw measurable lattice world data for reanchoring and the signed-clock web. -/
namespace Erdos101.Seed.Ordinal
open Filter MeasureTheory
open scoped ENNReal

structure Pointer (Ω I : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  shift : (ℤ × ℤ) → Ω → Ω
  zero (x) : shift 0 x = x
  add (z w x) : shift (z+w) x = shift w (shift z x)
  station (z) : MeasurePreserving (shift z) μ μ
  hot : Set Ω
  hot_meas : MeasurableSet hot
  read : I → Bool → Ω → (ℤ × ℤ)
  measure_read (i b) : Measurable (read i b)
  finite_sum (i) : (∫⁻ x, (((read i true x).1.natAbs+(read i true x).2.natAbs:ℕ):ℝ≥0∞) ∂μ) < ⊤
  reciprocal (i b) : ∀ᵐ x ∂μ, x ∈ hot → shift (read i b x) x ∈ hot ∧ read i (!b) (shift (read i b x) x) = -(read i b x)

end Erdos101.Seed.Ordinal
