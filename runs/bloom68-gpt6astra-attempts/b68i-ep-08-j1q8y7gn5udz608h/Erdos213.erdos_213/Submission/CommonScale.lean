import FormalConjecturesUtil

/-! A finite common-denominator lemma. This does not settle Erdős 213. -/

namespace Erdos213

/-- A finite family of rational numbers admits a positive integral common scale. -/
theorem exists_positive_integer_scale {ι : Type*} [Finite ι] (f : ι → ℚ) :
    ∃ d : ℤ, 0 < d ∧ ∀ i, ∃ z : ℤ, (d : ℚ) * f i = z := by
  obtain ⟨b, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) f
  have hb0 : (b : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.property
  refine ⟨(b : ℤ) ^ 2, sq_pos_of_ne_zero hb0, fun i => ?_⟩
  obtain ⟨z, hz⟩ := hb i
  change (z : ℚ) = (b : ℤ) • f i at hz
  rw [zsmul_eq_mul] at hz
  refine ⟨(b : ℤ) * z, ?_⟩
  push_cast
  rw [hz]
  ring

open EuclideanGeometry

/-- Every finite rational-distance family can be scaled to integer distances. -/
theorem scale_finite_rational_distances {ι : Type*} [Finite ι] (p : ι → ℝ²)
    (h : ∀ i j, dist (p i) (p j) ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ d : ℤ, 0 < d ∧ ∀ i j,
      dist ((d : ℝ) • p i) ((d : ℝ) • p j) ∈ Set.range (Int.cast : ℤ → ℝ) := by
  classical
  choose f hf using h
  obtain ⟨d, hd, hscale⟩ := exists_positive_integer_scale (fun ij : ι × ι => f ij.1 ij.2)
  refine ⟨d, hd, fun i j => ?_⟩
  obtain ⟨z, hz⟩ := hscale (i, j)
  refine ⟨z, ?_⟩
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (Int.cast_pos.mpr hd), ← hf i j]
  exact_mod_cast hz.symm

end Erdos213
