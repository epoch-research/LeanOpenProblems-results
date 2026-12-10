import Submission.SiegelTaylor
import Submission.SiegelDisk

/-!
# Removing the pole in the Landau–Siegel products

For `F(s) = ζ(s) L(s)`, the residue at `1` is `L 1`. The regular part is
`riemannZeta₀ s * L s + dslope L 1 s`, including at the pole itself. A bound
`M` on `L` on the closed disk `|s - 2| ≤ 3/2` costs only an absolute factor
`boundFactor` for the regular part. `taylorHypotheses` packages this estimate
with the sign conditions on `F`; `residue_lower_of_gap` gives the resulting
power lower bound on the real residue.
-/

namespace SiegelResidue

open Metric

/-- The unadjusted product. Kept reducible so a caller can use its own name for `F`. -/
noncomputable abbrev zetaProduct (L : ℂ → ℂ) (s : ℂ) : ℂ := riemannZeta s * L s

/-- Subtract the pole with residue `L 1`, using the derivative for the divided
difference of `L` at `1`. No value of `zetaProduct L` at the pole is used. -/
noncomputable def regularPart (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  riemannZeta₀ s * L s + dslope L 1 s

@[simp] theorem regularPart_one (L : ℂ → ℂ) :
    regularPart L 1 = (Real.eulerMascheroniConstant : ℂ) * L 1 + deriv L 1 := by
  simp [regularPart]

/-- Away from `1` the regular part is exactly the difference with the polar term. -/
theorem regularPart_eq_sub (L : ℂ → ℂ) {s : ℂ} (hs : s ≠ 1) :
    regularPart L s = zetaProduct L s - L 1 / (s - 1) := by
  rw [regularPart, dslope_of_ne L hs, slope_def_field, zetaProduct, riemannZeta_eq_inv_sub_add hs]
  simp only [div_eq_mul_inv]
  ring

private theorem one_mem_ball : (1 : ℂ) ∈ ball 2 (3 / 2) := by
  rw [mem_ball_iff_norm]
  norm_num

/-- Differentiability on the closed disk suffices, since the divided difference
is taken at an interior point. -/
theorem differentiableOn_regularPart {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (closedBall 2 (3 / 2))) :
    DifferentiableOn ℂ (regularPart L) (closedBall 2 (3 / 2)) :=
  (differentiable_riemannZeta₀.differentiableOn.mul hL).add
    ((Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem one_mem_ball)).2 hL)

/-- On the boundary the pole is at least `1/2` away. -/
theorem half_le_norm_sub_one {s : ℂ} (hs : s ∈ sphere 2 (3 / 2)) : 1 / 2 ≤ ‖s - 1‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub s 1 2
  rw [mem_sphere_iff_norm.mp hs] at h
  norm_num at h
  linarith

private noncomputable def zetaBound : ℝ := SiegelDisk.exists_riemannZeta_bound_on_sphere.choose

private theorem zetaBound_spec :
    0 < zetaBound ∧ ∀ s ∈ sphere (2 : ℂ) (3 / 2), ‖riemannZeta s‖ ≤ zetaBound :=
  SiegelDisk.exists_riemannZeta_bound_on_sphere.choose_spec

/-- An absolute factor: a fixed bound for `ζ` on the circle, plus `2` for the pole. -/
noncomputable def boundFactor : ℝ := zetaBound + 2

theorem boundFactor_pos : 0 < boundFactor := add_pos zetaBound_spec.1 (by norm_num)

private theorem norm_regularPart_le_on_sphere {L : ℂ → ℂ} {M : ℝ}
    (hM : ∀ s ∈ closedBall 2 (3 / 2), ‖L s‖ ≤ M) {s : ℂ} (hs : s ∈ sphere 2 (3 / 2)) :
    ‖regularPart L s‖ ≤ boundFactor * M := by
  have hd := half_le_norm_sub_one hs
  have hs' : s ≠ 1 := by rintro rfl; norm_num at hd
  have h₁ := hM 1 (ball_subset_closedBall one_mem_ball)
  rw [regularPart_eq_sub L hs']
  calc
    ‖zetaProduct L s - L 1 / (s - 1)‖ ≤ ‖riemannZeta s‖ * ‖L s‖ + ‖L 1‖ / ‖s - 1‖ := by
      simpa only [zetaProduct, norm_mul, norm_div] using
        norm_sub_le (zetaProduct L s) (L 1 / (s - 1))
    _ ≤ zetaBound * M + M / (1 / 2) := add_le_add
      (mul_le_mul (zetaBound_spec.2 s hs) (hM s (sphere_subset_closedBall hs)) (norm_nonneg _)
        zetaBound_spec.1.le)
      (div_le_div₀ ((norm_nonneg _).trans h₁) h₁ (by norm_num) hd)
    _ = boundFactor * M := by rw [boundFactor]; ring

/-- The same absolute factor bounds the regular part everywhere on the closed disk,
not just on the circle. There is no reality or sign assumption on `L 1` here. -/
theorem norm_regularPart_le_on_closedBall {L : ℂ → ℂ} {M : ℝ}
    (hL : DifferentiableOn ℂ L (closedBall 2 (3 / 2)))
    (hM : ∀ s ∈ closedBall 2 (3 / 2), ‖L s‖ ≤ M) {s : ℂ} (hs : s ∈ closedBall 2 (3 / 2)) :
    ‖regularPart L s‖ ≤ boundFactor * M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((differentiableOn_regularPart hL).diffContOnCl_ball Set.Subset.rfl)
    (fun _ hw ↦ norm_regularPart_le_on_sphere hM (frontier_ball_subset_sphere hw)) ?_
  rwa [closure_ball _ (by norm_num)]

/-- A single choice of `B > 0` works simultaneously for all `L` and `M`. -/
theorem exists_uniform_regularPart_bound :
    ∃ B > (0 : ℝ), ∀ (L : ℂ → ℂ) (M : ℝ), DifferentiableOn ℂ L (closedBall 2 (3 / 2)) →
      (∀ s ∈ closedBall 2 (3 / 2), ‖L s‖ ≤ M) →
      DifferentiableOn ℂ (regularPart L) (closedBall 2 (3 / 2)) ∧
        ∀ s ∈ closedBall 2 (3 / 2), ‖regularPart L s‖ ≤ B * M :=
  ⟨boundFactor, boundFactor_pos, fun _ _ hL hM ↦
    ⟨differentiableOn_regularPart hL, fun _ hs ↦ norm_regularPart_le_on_closedBall hL hM hs⟩⟩

/-- The prefactor in the residue lower bound depends only on the polynomial-bound
coefficient `A` and the evaluation point `β`, not on the level `q` or the function. -/
noncomputable def lowerConst (A β : ℝ) : ℝ := (1 - β) / (32 * max 1 (boundFactor * A))

theorem lowerConst_pos (A : ℝ) {β : ℝ} (hβ : β < 1) : 0 < lowerConst A β :=
  div_pos (sub_pos.mpr hβ) (mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _)))

section Taylor

variable {F L : ℂ → ℂ} {lam M β : ℝ}
  (hF : ∀ s ∈ closedBall 2 (3 / 2), s ≠ 1 → F s = zetaProduct L s)
  (hL : DifferentiableOn ℂ L (closedBall 2 (3 / 2)))
  (hM : ∀ s ∈ closedBall 2 (3 / 2), ‖L s‖ ≤ M)
  (hreal : L 1 = (lam : ℂ)) (hlam : 0 ≤ lam)
  (hcoeff : ∀ n : ℕ, 0 ≤ (-1 : ℝ) ^ n * (SiegelTaylor.coeff F n).re)
  (hcenter : 1 ≤ (F 2).re) (hβlo : 9 / 10 ≤ β) (hβhi : β < 1) (hβF : (F β).re ≤ 0)

include hF hL hM hreal hlam hcoeff hcenter hβlo hβhi hβF

/-- Supply just the data for `L` and the sign conditions on the caller's `F`.
Taking `lam := (L 1).re`, `hreal` says precisely that `L 1` is real. The
pointwise identity `hF` avoids any need to rewrite under `iteratedDeriv`: for
the two-factor product it is `rfl`, and for the four-factor product it is
associativity of multiplication. -/
theorem taylorHypotheses : SiegelTaylor.Hypotheses F (regularPart L) lam (boundFactor * M) β where
  residue_nonneg := hlam
  regular := differentiableOn_regularPart hL
  bound := fun _ hs ↦ norm_regularPart_le_on_closedBall hL hM hs
  decomp := fun s hs hs' ↦ by rw [hF s hs hs', regularPart_eq_sub L hs', hreal, sub_add_cancel]
  coeff_nonneg := hcoeff
  center := hcenter
  beta_lower := hβlo
  beta_lt_one := hβhi
  beta_nonpos := hβF

/-- A polynomial bound on `L` and a sufficiently small gap give a lower bound
`c * q ^ (-δ)` on the real residue. `lowerConst_pos A hβhi` gives `c > 0`.
All powers of `q` are real powers. -/
theorem residue_lower_of_gap {A q k δ : ℝ} (hq : 1 ≤ q) (hk : 0 ≤ k)
    (hpoly : M ≤ A * q ^ k) (hgap : 4 * k * (1 - β) ≤ δ) :
    lowerConst A β * q ^ (-δ) ≤ lam := by
  have ht := taylorHypotheses hF hL hM hreal hlam hcoeff hcenter hβlo hβhi hβF
  refine ht.residue_lower_of_gap (B := boundFactor * A) hq hk ?_ hgap
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpoly boundFactor_pos.le

end Taylor

end SiegelResidue
