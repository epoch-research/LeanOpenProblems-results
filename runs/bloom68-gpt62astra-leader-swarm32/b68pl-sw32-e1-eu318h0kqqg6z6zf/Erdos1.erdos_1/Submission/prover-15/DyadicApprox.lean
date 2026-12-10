import FormalConjecturesUtil

/-! # Rounding a buffered dyadic scaling -/

open Filter
open scoped Topology

namespace Erdos1Construction

theorem tendsto_inv_dyadic : Tendsto (fun m : ℕ => ((2 : ℚ)^m)⁻¹) atTop (𝓝 0) := by
  simpa only [inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℚ)⁻¹) (by norm_num) (by norm_num))

/-- Simultaneous degree of scaling for integer pencils and digit separation. -/
theorem exists_dyadic_pencil_scales (D : ℚ) (hD : 0 < D) (K : ℕ) :
    ∃ t : ℕ → ℤ,
      (∀ m : ℕ, (2 : ℚ)^m + (K : ℚ) ≤ (t m : ℚ)*D) ∧
      Tendsto (fun m : ℕ => (t m : ℚ)*D / (2 : ℚ)^m) atTop (𝓝 1) := by
  let t (m : ℕ) : ℤ := ⌈((2 : ℚ)^m + K)/D⌉
  have hlo (m : ℕ) : (2 : ℚ)^m + K ≤ (t m : ℚ) * D :=
    (div_le_iff₀ hD).1 (Int.le_ceil _)
  have hup (m : ℕ) : (t m : ℚ) * D ≤ (2 : ℚ)^m + (K : ℚ) + D := by
    have h : (t m : ℚ) ≤ ((2 : ℚ)^m + (K : ℚ))/D + 1 := (Int.ceil_lt_add_one _).le
    calc (t m : ℚ) * D ≤ (((2 : ℚ)^m + (K : ℚ))/D + 1) * D := by gcongr
         _ = _ := by field_simp
  have hu : Tendsto (fun m : ℕ => 1 + ((K : ℚ)+D)*((2 : ℚ)^m)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℚ))).add (tendsto_inv_dyadic.const_mul ((K : ℚ)+D))
  refine ⟨t, hlo, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_⟩
  · intro m
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℚ)^m)).2
    simpa using (le_trans (le_add_of_nonneg_right (by positivity)) (hlo m))
  · intro m
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℚ)^m)).2
    calc (t m : ℚ) * D ≤ (2 : ℚ)^m + K + D := hup m
         _ = _ := by rw [add_mul, mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℚ)^m ≠ 0)]; ring

/-- The normalized integral pencil converges to the initial rational matrix. -/
theorem tendsto_dyadic_pencil {I J : Type*} (A E : Matrix I J ℤ) (T : Matrix I J ℚ)
    {D : ℚ} (hA : ∀ i j, (A i j : ℚ) = D * T i j)
    (t : ℕ → ℤ) (ht : Tendsto (fun m : ℕ => (t m : ℚ) * D / (2 : ℚ)^m) atTop (𝓝 1)) :
    Tendsto (fun m : ℕ => ((2 : ℚ)^m)⁻¹ • ((t m • A + E).map (Int.castRingHom ℚ)))
      atTop (𝓝 T) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have h1 := ht.mul_const (T i j)
  have h2 := tendsto_inv_dyadic.mul_const ((E i j : ℤ) : ℚ)
  convert h1.add h2 using 1
  · ext m
    simp [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, hA,
      div_eq_mul_inv]
    ring
  · simp

/-- Entrywise convergence and the buffering inequality, in the shapes used by the
perturbation and normal-vector estimates. -/
theorem exists_dyadic_pencil {I J : Type*} {D : ℚ} (hD : 0 < D) (K : ℕ)
    (A E : Matrix I J ℤ) (T : Matrix I J ℚ) (hA : ∀ i j, (A i j : ℚ) = D * T i j) :
    ∃ t : ℕ → ℤ,
      (∀ m : ℕ, (2 : ℚ)^m + (K : ℚ) ≤ (t m : ℚ)*D) ∧ ∀ i j,
      Tendsto (fun m : ℕ => ((t m • A + E) i j : ℚ) / (2 : ℚ)^m) atTop (𝓝 (T i j)) := by
  obtain ⟨t, hlo, ht⟩ := exists_dyadic_pencil_scales D hD K
  refine ⟨t, hlo, fun i j => ?_⟩
  have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_dyadic_pencil A E T hA t ht) i) j
  simpa [Matrix.smul_apply, Matrix.map_apply, div_eq_mul_inv, mul_comm] using h

end Erdos1Construction
