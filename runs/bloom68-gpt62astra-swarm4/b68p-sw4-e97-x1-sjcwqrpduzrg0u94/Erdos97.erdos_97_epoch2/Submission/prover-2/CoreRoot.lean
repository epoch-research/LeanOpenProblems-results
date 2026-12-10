import Submission.CorePoly

/-!
# From the integer certificates to an exact root

On the sup-norm ball of radius `1 / R` about `x0`, the map `z ↦ z - B *ᵥ barF z`
is a contraction. Here `B` is the integer witness divided by `U`. Only the two-point
Taylor bound on the ball and the residual at its center are needed; neither the
function nor the preconditioner has to be inverted explicitly.
-/

namespace E97Core
open Matrix
noncomputable section

set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

/-- An entrywise estimate of a real `Row` matrix yields an induced sup-norm estimate. -/
private theorem mulVec_bound (A : Matrix Row Row ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i j, |A i j| ≤ c) (v : Row → ℝ) : ‖A *ᵥ v‖ ≤ (337 * c) * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  change ‖∑ j, A i j * v j‖ ≤ _
  calc
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Row, c * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hA i j)
        (norm_le_pi_norm v j) (norm_nonneg _) hc
    _ = _ := by simp [mul_assoc, Row]

private def precond (bI : Row → Row → ℤ) : Matrix Row Row ℝ :=
  fun r e => (bI r e : ℝ) / (U : ℝ)

private def jac : Matrix Row Row ℝ := jmid

private theorem precond_bound {bI : Row → Row → ℤ}
    (hbi : ∀ r e, |bI r e| ≤ 2^198 * U) (r e : Row) :
    |precond bI r e| ≤ 2^198 := by
  have hU : 0 < (U : ℝ) := by exact_mod_cast U_pos
  rw [precond, abs_div, abs_of_pos hU, div_le_iff₀ hU]
  exact_mod_cast hbi r e

private theorem defect_bound {bI : Row → Row → ℤ}
    (hbj : ∀ r a : Row,
      |(∑ e, bI r e * jI e a) - (if r = a then U * D * K else 0)| * 2^200 ≤ U * D * K)
    (r a : Row) : |((1 : Matrix Row Row ℝ) - precond bI * jac) r a| ≤ 1 / 2^200 := by
  let den := (U : ℝ) * (D : ℝ) * (K : ℝ)
  have hden : 0 < den := by
    dsimp only [den]
    exact_mod_cast mul_pos (mul_pos U_pos D_pos) K_pos
  let dot := ∑ e, bI r e * jI e a
  let diag : ℝ := if r = a then den else 0
  have hprod : (precond bI * jac) r a = (dot : ℝ) / den := by
    dsimp only [dot]
    rw [Matrix.mul_apply, Int.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    simp only [precond, jac, jmid, den, Int.cast_mul]
    ring
  have hdiag : (1 : Matrix Row Row ℝ) r a = diag / den := by
    by_cases h : r = a <;> simp [Matrix.one_apply, diag, h, hden.ne']
  have hcast : |(dot : ℝ) - ((if r = a then U * D * K else 0 : ℤ) : ℝ)| * (2 : ℝ)^200 ≤
      ((U * D * K : ℤ) : ℝ) := by exact_mod_cast hbj r a
  have h : |(dot : ℝ) - diag| * (2 : ℝ)^200 ≤ den := by
    simpa only [Int.cast_ite, Int.cast_mul, Int.cast_zero, diag, den] using hcast
  rw [Matrix.sub_apply, hdiag, hprod, ← sub_div, abs_div, abs_of_pos hden, abs_sub_comm]
  exact (div_le_div_iff₀ hden (by positivity)).2 (by simpa only [one_mul] using h)

private theorem residual_bound (hfi : ∀ e : Row, |fI e| * 2^500 ≤ D * K^2)
    (hcenter : ∀ e, |barF x0 e - fmid e| ≤ 16 / (D : ℝ)) (e : Row) :
    |barF x0 e| ≤ 16 / (D : ℝ) + 1 / 2^500 := by
  have hden : 0 < (D : ℝ) * (K : ℝ)^2 := by exact_mod_cast mul_pos D_pos (pow_pos K_pos 2)
  have hm : |fmid e| ≤ (1 : ℝ) / 2^500 := by
    rw [fmid, abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by positivity), one_mul]
    exact_mod_cast hfi e
  calc
    _ = |(barF x0 e - fmid e) + fmid e| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hcenter e) hm)

/-- A defect smaller than one makes `BJ` injective; since it is square, it is
surjective. Its left factor `B` is then surjective, hence injective as well. -/
private theorem precond_injective (B J : Matrix Row Row ℝ) {k : ℝ} (hk : k < 1)
    (hdef : ∀ v : Row → ℝ, ‖v - (B * J) *ᵥ v‖ ≤ k * ‖v‖) : Function.Injective B.mulVecLin := by
  have hBJ : Function.Injective (B * J).mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change (B * J) *ᵥ v = 0 at hv
    have h := hdef v
    rw [hv, sub_zero] at h
    by_contra hn
    have hlt := mul_lt_mul_of_pos_right hk (norm_pos_iff.mpr hn)
    exact (not_lt_of_ge h) (by simpa only [one_mul] using hlt)
  apply LinearMap.injective_iff_surjective.mpr
  intro w
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hBJ) w
  exact ⟨J *ᵥ v, (Matrix.mulVec_mulVec v B J).trans hv⟩

/-- Integer residual and inverse certificates, together with uniform analytic estimates,
force a simultaneous exact zero of all 337 bars in the certified sup-norm ball.

`err` is inferred from `hdiff`. For the usual `32 / D + 32 / R` error, the final
scalar inequality is discharged automatically. A different estimate can supply `herr`.
-/
theorem core_root (bI : Row → Row → ℤ)
    (hbi : ∀ r e : Row, |bI r e| ≤ 2^198 * U)
    (hbj : ∀ r a : Row,
      |(∑ e, bI r e * jI e a) - (if r = a then U * D * K else 0)| * 2^200 ≤ U * D * K)
    (hfi : ∀ e : Row, |fI e| * 2^500 ≤ D * K^2)
    (hcenter : ∀ e : Row, |barF x0 e - fmid e| ≤ 16 / (D : ℝ)) {err : ℝ}
    (hdiff : ∀ p q : Row → ℝ, ‖p - x0‖ ≤ 1 / (R : ℝ) → ‖q - x0‖ ≤ 1 / (R : ℝ) →
      ∀ e : Row, |barF p e - barF q e - ∑ a, jmid e a * (p a - q a)| ≤ err * ‖p - q‖)
    (herr : err ≤ (65536 / (D : ℝ) + 65536 / (R : ℝ)) * 337 := by
      set_option exponentiation.threshold 2048 in norm_num [D, R]) :
    ∃ z : Row → ℝ, ‖z - x0‖ ≤ 1 / (R : ℝ) ∧ ∀ e, barF z e = 0 := by
  let B := precond bI
  let β : ℝ := 337 * 2^198
  let t : ℝ := 337 * (1 / 2^200)
  let u := (65536 / (D : ℝ) + 65536 / (R : ℝ)) * 337
  let m := 16 / (D : ℝ) + 1 / 2^500
  let rad := 1 / (R : ℝ)
  have hD : 0 < (D : ℝ) := by exact_mod_cast D_pos
  have hR : 0 < (R : ℝ) := by exact_mod_cast R_pos
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hβ : 0 ≤ β := by norm_num [β]
  have hrad : 0 ≤ rad := by dsimp only [rad]; positivity
  have hB (v : Row → ℝ) : ‖B *ᵥ v‖ ≤ β * ‖v‖ :=
    mulVec_bound B (by positivity) (precond_bound hbi) v
  have hdef (v : Row → ℝ) : ‖v - (B * jac) *ᵥ v‖ ≤ t * ‖v‖ := by
    simpa only [Matrix.sub_mulVec, Matrix.one_mulVec] using
      mulVec_bound ((1 : Matrix Row Row ℝ) - B * jac) (by positivity) (defect_bound hbj) v
  have hBinj := precond_injective B jac (by norm_num [t] : t < 1) hdef
  have hL : t + β * u ≤ 1 / 2 := by norm_num [t, β, u, D, R]
  have hM : β * m ≤ rad / 2 := by norm_num [β, m, rad, D, R]
  let G := fun z : Row → ℝ => z - B *ᵥ barF z
  let T := Metric.closedBall x0 rad
  have hcenter_mem : x0 ∈ T := Metric.mem_closedBall_self hrad
  have mem {p : Row → ℝ} (hp : p ∈ T) : ‖p - x0‖ ≤ rad := by
    rw [← dist_eq_norm]
    exact hp
  -- The increment of G consists of the linear defect and the preconditioned remainder.
  have hG (p q : Row → ℝ) (hp : p ∈ T) (hq : q ∈ T) :
      dist (G p) (G q) ≤ (1 / 2 : ℝ) * dist p q := by
    rw [dist_eq_norm, dist_eq_norm]
    let v := p - q
    let w := (barF p - barF q) - jac *ᵥ v
    have hw : ‖w‖ ≤ u * ‖v‖ := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hu (norm_nonneg _))).2
      intro e
      exact (hdiff p q (mem hp) (mem hq) e).trans (mul_le_mul_of_nonneg_right herr (norm_nonneg _))
    have heq : G p - G q = (v - (B * jac) *ᵥ v) - B *ᵥ w := by
      dsimp only [G, v, w]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      abel
    rw [heq]
    calc
      _ ≤ ‖v - (B * jac) *ᵥ v‖ + ‖B *ᵥ w‖ := norm_sub_le _ _
      _ ≤ t * ‖v‖ + β * (u * ‖v‖) :=
        add_le_add (hdef v) ((hB w).trans (mul_le_mul_of_nonneg_left hw hβ))
      _ = (t + β * u) * ‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hL (norm_nonneg v)
  have hGcenter : dist (G x0) x0 ≤ rad / 2 := by
    have hf : ‖barF x0‖ ≤ m := (pi_norm_le_iff_of_nonneg hm).2 (residual_bound hfi hcenter)
    calc
      dist (G x0) x0 = ‖B *ᵥ barF x0‖ := by simp [G]
      _ ≤ β * ‖barF x0‖ := hB _
      _ ≤ β * m := mul_le_mul_of_nonneg_left hf hβ
      _ ≤ _ := hM
  have maps : Set.MapsTo G T T := by
    intro p hp
    apply (dist_triangle (G p) (G x0) x0).trans
    have hd := hG p x0 hp hcenter_mem
    change dist p x0 ≤ rad at hp
    linarith
  have hcontr : ContractingWith (1 / 2 : NNReal) (maps.restrict G T T) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro p q
    change dist (G p) (G q) ≤ ((1 / 2 : NNReal) : ℝ) * dist (p : Row → ℝ) q
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hG p q p.2 q.2
  obtain ⟨z, hz, hfix, _⟩ := ContractingWith.exists_fixedPoint'
    (Metric.isClosed_closedBall (x := x0) (ε := rad)).isComplete maps hcontr hcenter_mem
    (edist_ne_top x0 (G x0))
  have hzero : B *ᵥ barF z = 0 := sub_eq_self.mp (show z - B *ᵥ barF z = z from hfix)
  have hzF : barF z = 0 := hBinj (hzero.trans (map_zero B.mulVecLin).symm)
  exact ⟨z, mem hz, fun e => congrFun hzF e⟩

end
end E97Core
