import FormalConjecturesUtil

/-!
# From a cubic block-count bound to a vanishing open count

All hypotheses are numerical. After removing a factor of `M` from the cubic, the
right-hand side is affine in `M`. Substituting `M ≤ n * D ^ 3` there, and dividing
by `(n * D ^ 3) ^ 2`, exposes the four errors `1/D`, `1/n`, `D/n`, and `B/n²`.
-/

namespace Trident.OpenTriple

open Filter
open scoped Topology

/-- The finite normalized square estimate, including the case of no good blocks. -/
theorem normalized_blocks_sq_le (n D M B s k : ℕ) (hn : 0 < n) (hD : 0 < D)
    (hM : M ≤ n * D ^ 3)
    (hcubic : M ^ 3 ≤ s * (9 * k * n * D ^ 2) * M ^ 2 +
      s ^ 2 * (9 * (n + n * D + B) * D ^ 6 + 27 * M * k * D ^ 4) * M +
      s ^ 3 * (27 * M ^ 2 * k * D ^ 4)) :
    ((M : ℝ) / (n * (D : ℝ) ^ 3)) ^ 2 ≤
      9 * (s : ℝ) * k * (D : ℝ)⁻¹ +
      9 * (s : ℝ) ^ 2 * ((n : ℝ)⁻¹ + (D : ℝ) / n + (B : ℝ) / (n : ℝ) ^ 2) +
      27 * ((s : ℝ) ^ 2 + (s : ℝ) ^ 3) * k * ((D : ℝ) / n) := by
  let A := 9 * s * k * n * D ^ 2 + 27 * (s ^ 2 + s ^ 3) * k * D ^ 4
  let E := 9 * s ^ 2 * (n + n * D + B) * D ^ 6
  have hsq : M ^ 2 ≤ A * M + E := by
    rcases Nat.eq_zero_or_pos M with h | h
    · simp [h]
    · refine Nat.le_of_mul_le_mul_right (c := M) ?_ h
      calc
        M ^ 2 * M = M ^ 3 := by ring
        _ ≤ _ := hcubic
        _ = _ := by dsimp only [A, E]; ring
  have hbound := hsq.trans (Nat.add_le_add_right (Nat.mul_le_mul_left A hM) E)
  have hr : (M : ℝ) ^ 2 ≤ (A : ℝ) * (n * (D : ℝ) ^ 3) + E := by exact_mod_cast hbound
  calc
    _ = (M : ℝ) ^ 2 / (n * (D : ℝ) ^ 3) ^ 2 := div_pow ..
    _ ≤ ((A : ℝ) * (n * (D : ℝ) ^ 3) + E) / (n * (D : ℝ) ^ 3) ^ 2 :=
      div_le_div_of_nonneg_right hr (by positivity)
    _ = _ := by
      dsimp only [A, E]
      push_cast
      field_simp [Nat.cast_ne_zero.mpr hn.ne', Nat.cast_ne_zero.mpr hD.ne']
      ring

/-- On `n ≤ D²` the raw-to-clean error, on the `n D³` scale, is at most `L/n²`. -/
private theorem normalized_raw_le {n D M O L : ℝ} (hn : 0 < n) (hD : 0 < D)
    (hL : 0 ≤ L) (hnD : n ≤ D ^ 2) (hO : O ≤ M + D * L) :
    O / (n * D ^ 3) ≤ M / (n * D ^ 3) + L / n ^ 2 := by
  have herr : D * L / (n * D ^ 3) ≤ L / n ^ 2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      D * L * n ^ 2 = (D * L * n) * n := by ring
      _ ≤ (D * L * n) * D ^ 2 := mul_le_mul_of_nonneg_left hnD (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (M + D * L) / (n * D ^ 3) := div_le_div_of_nonneg_right hO (by positivity)
    _ = M / (n * D ^ 3) + D * L / (n * D ^ 3) := add_div ..
    _ ≤ _ := add_le_add le_rfl herr

/-- The raw open count is `o(n D³)` under the cubic block bound and vanishing
ordered-pair and weighted-pair errors. No graph structure is needed. -/
theorem tendsto_raw_open_div (n D M B O L : ℕ → ℕ) (s k : ℕ)
    (hn : Tendsto n atTop atTop) (hD : Tendsto D atTop atTop)
    (hDn : Tendsto (fun i => (D i : ℝ) / n i) atTop (𝓝 0))
    (hB : Tendsto (fun i => (B i : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0))
    (hL : Tendsto (fun i => (L i : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0))
    (hnD : ∀ᶠ i in atTop, n i ≤ D i ^ 2)
    (hM : ∀ i, M i ≤ n i * D i ^ 3)
    (hO : ∀ i, O i ≤ M i + D i * L i)
    (hcubic : ∀ i, M i ^ 3 ≤ s * (9 * k * n i * D i ^ 2) * M i ^ 2 +
      s ^ 2 * (9 * (n i + n i * D i + B i) * D i ^ 6 + 27 * M i * k * D i ^ 4) * M i +
      s ^ 3 * (27 * M i ^ 2 * k * D i ^ 4)) :
    Tendsto (fun i => (O i : ℝ) / (n i * (D i : ℝ) ^ 3)) atTop (𝓝 0) := by
  have hnInv : Tendsto (fun i => (n i : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_iff.mpr hn)
  have hDInv : Tendsto (fun i => (D i : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_iff.mpr hD)
  have hupper := ((hDInv.const_mul (9 * (s : ℝ) * k)).add
    (((hnInv.add hDn).add hB).const_mul (9 * (s : ℝ) ^ 2))).add
    (hDn.const_mul (27 * ((s : ℝ) ^ 2 + (s : ℝ) ^ 3) * k))
  simp only [mul_zero, add_zero] at hupper
  have hsq : Tendsto (fun i => ((M i : ℝ) / (n i * (D i : ℝ) ^ 3)) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i => sq_nonneg _) ?_ hupper
    filter_upwards [hn.eventually_gt_atTop 0, hD.eventually_gt_atTop 0] with i hni hDi
    exact normalized_blocks_sq_le _ _ _ _ s k hni hDi (hM i) (hcubic i)
  have hnn (i : ℕ) : 0 ≤ (M i : ℝ) / (n i * (D i : ℝ) ^ 3) := by positivity
  have hclean : Tendsto (fun i => (M i : ℝ) / (n i * (D i : ℝ) ^ 3)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (hnn _), Real.sqrt_zero] using hsq.sqrt
  have hsum := hclean.add hL
  rw [add_zero] at hsum
  refine squeeze_zero' (.of_forall fun i => by positivity) ?_ hsum
  filter_upwards [hn.eventually_gt_atTop 0, hD.eventually_gt_atTop 0, hnD] with i hni hDi hsize
  exact normalized_raw_le (Nat.cast_pos.mpr hni) (Nat.cast_pos.mpr hDi) (Nat.cast_nonneg _)
    (by exact_mod_cast hsize) (by exact_mod_cast hO i)

/-- A degree asymptotic to `5 √n` supplies all three degree hypotheses of
`tendsto_raw_open_div`. -/
theorem degree_limits_of_div_sqrt_five (n D : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (h5 : Tendsto (fun i => (D i : ℝ) / Real.sqrt (n i)) atTop (𝓝 5)) :
    Tendsto D atTop atTop ∧ Tendsto (fun i => (D i : ℝ) / n i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, n i ≤ D i ^ 2 := by
  have hroot : Tendsto (fun i => Real.sqrt (n i)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_iff.mpr hn)
  have hge : (fun i => Real.sqrt (n i)) ≤ᶠ[atTop] (fun i => (D i : ℝ)) := by
    filter_upwards [hn.eventually_gt_atTop 0,
      h5.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 5))] with i hni hi
    exact (one_le_div (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hni))).mp hi.le
  refine ⟨tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' _ hge hroot), ?_, ?_⟩
  · simpa only [div_div, Real.mul_self_sqrt (Nat.cast_nonneg _)] using h5.div_atTop hroot
  · filter_upwards [hge] with i hi
    exact_mod_cast (Real.sqrt_le_left (Nat.cast_nonneg (D i))).mp hi

/-- Square-root-scale version of the raw open count limit. -/
theorem tendsto_raw_open_div_of_div_sqrt_five (n D M B O L : ℕ → ℕ) (s k : ℕ)
    (hn : Tendsto n atTop atTop)
    (h5 : Tendsto (fun i => (D i : ℝ) / Real.sqrt (n i)) atTop (𝓝 5))
    (hB : Tendsto (fun i => (B i : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0))
    (hL : Tendsto (fun i => (L i : ℝ) / (n i : ℝ) ^ 2) atTop (𝓝 0))
    (hM : ∀ i, M i ≤ n i * D i ^ 3)
    (hO : ∀ i, O i ≤ M i + D i * L i)
    (hcubic : ∀ i, M i ^ 3 ≤ s * (9 * k * n i * D i ^ 2) * M i ^ 2 +
      s ^ 2 * (9 * (n i + n i * D i + B i) * D i ^ 6 + 27 * M i * k * D i ^ 4) * M i +
      s ^ 3 * (27 * M i ^ 2 * k * D i ^ 4)) :
    Tendsto (fun i => (O i : ℝ) / (n i * (D i : ℝ) ^ 3)) atTop (𝓝 0) := by
  obtain ⟨hD, hDn, hnD⟩ := degree_limits_of_div_sqrt_five n D hn h5
  exact tendsto_raw_open_div n D M B O L s k hn hD hDn hB hL hnD hM hO hcubic

end Trident.OpenTriple
