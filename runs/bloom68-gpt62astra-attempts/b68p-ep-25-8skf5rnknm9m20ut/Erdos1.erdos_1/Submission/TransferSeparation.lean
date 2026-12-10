import Submission.TransferFrame

/-! Stability of the open-cube condition for the integer transfer. -/

namespace Erdos1.Construction.Transfer

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

variable {d : ℕ}

/-- Divide an integer frame by the side length of the forbidden cube. -/
noncomputable def normalized {n : ℕ} (k : ℕ) (M : Sq n ℤ) : Sq n ℝ :=
  ((2 : ℝ)^k)⁻¹ • (Int.castRingHom ℝ).mapMatrix M

/-- The top square block is nonsingular, so the original column coordinates
are bounded in terms of the graph vector, in sup norm. -/
private theorem control (P : Sq d ℝ) (hp : P.det ≠ 0) (v : Fin d → ℝ) :
    ‖v‖ ≤ ‖P⁻¹‖ * ‖columns (stair P) *ᵥ v‖ := by
  have hv : P⁻¹ *ᵥ (P *ᵥ v) = v := by
    rw [mulVec_mulVec, nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hp), one_mulVec]
  calc
    ‖v‖ = ‖P⁻¹ *ᵥ (P *ᵥ v)‖ := congrArg norm hv.symm
    _ ≤ ‖P⁻¹‖ * ‖P *ᵥ v‖ := linfty_opNorm_mulVec ..
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      simpa only [columns_stair_mulVec_top] using
        norm_le_pi_norm (columns (stair P) *ᵥ v) i.castSucc

/-- Inflation by `c > 1` pays for the small operator-norm difference between
an approximating real matrix `U` and the inflated limiting chart. -/
private theorem le_perturbed (P : Sq d ℝ) (hp : P.det ≠ 0) (c : ℝ) (hc : 1 < c)
    (U : Matrix (Fin (d+1)) (Fin d) ℝ)
    (he : ‖U - c • columns (stair P)‖ * ‖P⁻¹‖ ≤ c - 1) (v : Fin d → ℝ) :
    ‖columns (stair P) *ᵥ v‖ ≤ ‖U *ᵥ v‖ := by
  let B := columns (stair P)
  have herr : ‖(U - c • B) *ᵥ v‖ ≤ (c - 1) * ‖B *ᵥ v‖ := calc
    _ ≤ ‖U - c • B‖ * ‖v‖ := linfty_opNorm_mulVec ..
    _ ≤ ‖U - c • B‖ * (‖P⁻¹‖ * ‖B *ᵥ v‖) :=
      mul_le_mul_of_nonneg_left (control P hp v) (norm_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  have ht := norm_le_norm_add_norm_sub (U *ᵥ v) ((c • B) *ᵥ v)
  rw [← sub_mulVec, smul_mulVec, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ c)] at ht
  change ‖B *ᵥ v‖ ≤ _
  linarith only [ht, herr]

/-- Restate `ChartOK` in the real sup norm on the graph. -/
private theorem zero_of_small_graph (T : Sq d ℚ) (hok : ChartOK T) (z : Fin d → ℤ)
    (hz : ‖columns (stair ((Rat.castHom ℝ).mapMatrix T)) *ᵥ (fun j => (z j : ℝ))‖ < 1) :
    z = 0 := by
  let v := fun j => (z j : ℚ)
  let P := (Rat.castHom ℝ).mapMatrix T
  have hcast (i : Fin d) : ((T *ᵥ v) i : ℝ) = (P *ᵥ fun j => (z j : ℝ)) i := by
    simpa only [P, RingHom.mapMatrix_apply, v, Function.comp_def, Rat.coe_castHom,
      Rat.cast_intCast] using (Rat.castHom ℝ).map_mulVec T v i
  have hall := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).1 hz
  apply hok z
  · intro i
    have h := hall i.castSucc
    rw [columns_stair_mulVec_top, ← hcast, Real.norm_eq_abs] at h
    exact_mod_cast h
  · have h := hall (Fin.last d)
    rw [columns_stair_mulVec_last, norm_neg, Real.norm_eq_abs] at h
    change |∑ i, (P *ᵥ fun j => (z j : ℝ)) i| < 1 at h
    simp only [← hcast] at h
    exact_mod_cast h

/-- For large `k`, the integral kernel parametrized by the trailing columns
has no nonzero point in the open cube of radius `2^k`. -/
theorem eventually_shortFree (T : Sq d ℚ) (hn : T.det ≠ 0) (hok : ChartOK T)
    (c : ℝ) (hc : 1 < c) (M : ℕ → Sq (d+1) ℤ) (hdet : ∀ k, (M k).det = 1)
    (hM : Tendsto (fun k => normalized k (M k)) atTop
      (𝓝 (c • stair ((Rat.castHom ℝ).mapMatrix T)))) :
    ∀ᶠ k in atTop, ShortFree (weights (M k)) k := by
  let P := (Rat.castHom ℝ).mapMatrix T
  let B := columns (stair P)
  let U := fun k => columns (normalized k (M k))
  have hp : P.det ≠ 0 := by
    rw [show P = _ from rfl, ← RingHom.map_det]
    change (T.det : ℝ) ≠ 0
    exact_mod_cast hn
  have hU : Tendsto U atTop (𝓝 (c • B)) := by
    have hcont : Continuous (columns (d := d) (R := ℝ)) := by
      unfold columns
      fun_prop
    exact columns_smul c (stair P) ▸ hcont.continuousAt.tendsto.comp hM
  have herr : Tendsto (fun k => ‖U k - c • B‖ * ‖P⁻¹‖) atTop (𝓝 0) := by
    simpa using ((hU.sub (tendsto_const_nhds (x := c • B))).norm.mul_const ‖P⁻¹‖)
  filter_upwards [herr.eventually_lt_const (sub_pos.mpr hc)] with k hk
  intro x hx hrel
  obtain ⟨z, hz⟩ := kernel_param (M k) (hdet k) x hrel
  let v := fun j => (z j : ℝ)
  have hcast : (columns (M k)).map (Int.castRingHom ℝ) *ᵥ v = fun i => (x i : ℝ) := by
    funext i
    rw [hz]
    exact ((Int.castRingHom ℝ).map_mulVec (columns (M k)) z i).symm
  have hpos : 0 < (2 : ℝ)^k := by positivity
  have hxR : ‖fun i => (x i : ℝ)‖ < (2 : ℝ)^k := by
    apply (pi_norm_lt_iff hpos).2
    intro i
    rw [Real.norm_eq_abs]
    exact_mod_cast hx i
  have hsmall : ‖U k *ᵥ v‖ < 1 := calc
    _ = ((2 : ℝ)^k)⁻¹ * ‖fun i => (x i : ℝ)‖ := by
      dsimp only [U, normalized]
      rw [columns_smul, ← map_columns, smul_mulVec, hcast, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    _ < ((2 : ℝ)^k)⁻¹ * (2 : ℝ)^k := mul_lt_mul_of_pos_left hxR (inv_pos.mpr hpos)
    _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hz0 := zero_of_small_graph T hok z ((le_perturbed P hp c hc (U k) hk.le v).trans_lt hsmall)
  simpa [hz0] using hz

end Erdos1.Construction.Transfer
