import Submission.ApproxNorm

/-! The leading cofactor limit, obtained by continuity of determinant rather
than by a polynomial coefficient expansion. -/

open Matrix Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false

namespace DSSCounterexample.Approx

lemma continuous_normal {d : ℕ} (j : Fin (d+1)) :
    Continuous (fun B : Matrix (Fin d) (Fin (d+1)) ℝ => normal B j) := by
  unfold normal
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using (continuous_const : Continuous (fun _ : Matrix (Fin d) (Fin (d+1)) ℝ =>
      (Pi.single (M := fun _ : Fin (d+1) => ℝ) j 1) k))
  · change Continuous (fun a : Matrix (Fin d) (Fin (d+1)) ℝ => a i k)
    fun_prop

lemma normal_limit {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (F : Matrix (Fin d) (Fin (d+1)) ℤ) (C₀ : ℕ) (j : Fin (d+1)) :
    Tendsto (fun h : ℕ =>
      ((normal (((2 ^ h + C₀ : ℕ) : ℤ) • augment M + F) j : ℤ) : ℝ) /
        ((2 : ℝ) ^ h) ^ d) atTop (𝓝 (M.det : ℝ)) := by
  let B := realMat (augment M)
  let D : Matrix (Fin d) (Fin (d+1)) ℝ := (C₀ : ℝ) • B + realMat F
  let X : ℕ → Matrix (Fin d) (Fin (d+1)) ℝ := fun h => B + ((2 : ℝ) ^ h)⁻¹ • D
  have hinv : Tendsto (fun h : ℕ => ((2 : ℝ) ^ h)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).inv_tendsto_atTop
  have hX : Tendsto X atTop (𝓝 B) := by
    have h := (tendsto_const_nhds (x := B)).add (hinv.smul (tendsto_const_nhds (x := D)))
    simpa [X] using h
  have hN := (continuous_normal j).continuousAt.tendsto.comp hX
  have hXeq (h : ℕ) : X h = ((2 : ℝ) ^ h)⁻¹ •
      realMat (((2 ^ h + C₀ : ℕ) : ℤ) • augment M + F) := by
    rw [real_affine]
    ext i k
    simp only [X, D, B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    have hq : (2 : ℝ) ^ h ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hNeq (h : ℕ) : normal (X h) j =
      ((normal (((2 ^ h + C₀ : ℕ) : ℤ) • augment M + F) j : ℤ) : ℝ) / ((2 : ℝ) ^ h) ^ d := by
    rw [hXeq, normal_smul]
    rw [← normal_map (Int.castRingHom ℝ)]
    simp [div_eq_mul_inv, inv_pow, mul_comm]
  have hB : normal B j = (M.det : ℝ) := by
    rw [show B = realMat (augment M) from rfl, ← normal_map (Int.castRingHom ℝ), normal_augment]
    rfl
  change Tendsto (fun h => normal (X h) j) atTop (𝓝 (normal B j)) at hN
  simp_rw [hNeq, hB] at hN
  exact hN

/-- All oriented cofactors are eventually positive and simultaneously satisfy
an arbitrarily sharp normalized upper bound. -/
lemma eventual_normals {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0)
    (F : Matrix (Fin d) (Fin (d+1)) ℤ) (C₀ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ j : Fin (d+1),
      0 < M.det.sign * normal (((2 ^ h + C₀ : ℕ) : ℤ) • augment M + F) j ∧
      ((M.det.sign * normal (((2 ^ h + C₀ : ℕ) : ℤ) • augment M + F) j : ℤ) : ℝ) /
        ((2 : ℝ) ^ h) ^ d < |(M.det : ℝ)| + ε := by
  apply eventually_all.mpr
  intro j
  have hlim : Tendsto (fun h : ℕ =>
      ((M.det.sign * normal (((2 ^ h + C₀ : ℕ) : ℤ) • augment M + F) j : ℤ) : ℝ) /
        ((2 : ℝ) ^ h) ^ d) atTop (𝓝 |(M.det : ℝ)|) := by
    have h := (normal_limit M F C₀ j).const_mul (M.det.sign : ℝ)
    have hsign : (M.det.sign : ℝ) * (M.det : ℝ) = |(M.det : ℝ)| := by
      exact_mod_cast (show M.det.sign * M.det = |M.det| by simp)
    simpa only [Int.cast_mul, mul_div_assoc, hsign] using h
  have hpos : 0 < |(M.det : ℝ)| := abs_pos.mpr (by exact_mod_cast hdet)
  have hp := (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt hlim hpos
  have hu := hlim.eventually_lt (tendsto_const_nhds (x := |(M.det : ℝ)| + ε)) (by linarith)
  filter_upwards [hp, hu] with h hp hu
  refine ⟨?_, hu⟩
  have hp' := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < ((2 : ℝ) ^ h) ^ d)).mp hp
  exact_mod_cast hp'

end DSSCounterexample.Approx
