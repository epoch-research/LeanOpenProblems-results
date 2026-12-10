import Mathlib

/-! # Independent angular perturbation at a nonradial contact -/

open Set Filter
open scoped Topology
noncomputable section

namespace Arc

/-- Phase with counterclockwise angle `t` in radians. -/
def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

/-- `z` is a displacement **from** the fixed centre `c`. -/
def position (c z : ℂ) (t : ℝ) : ℂ := c + phase t * z

/-- Determinant of the two displacements, with the sign convention of `SAT.Geometry`. -/
def radialDet (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem phase_add (t u : ℝ) : phase (t+u) = phase t * phase u := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem continuous_position (c z : ℂ) : Continuous (position c z) := by
  unfold position phase; fun_prop

/-- Remove a common translation and rotation from the perturbed distance. -/
theorem dist_position_add (c x y : ℂ) (t u : ℝ) :
    dist (position c x (t+u)) (position c y t) = dist (phase u*x) y := by
  simp only [position, phase_add, dist_eq_norm, add_sub_add_left_eq_sub, mul_assoc, ← mul_sub,
    norm_mul, norm_phase, one_mul]

@[simp] theorem dist_position (c x y : ℂ) (t : ℝ) :
    dist (position c x t) (position c y t) = dist x y := by
  simpa using dist_position_add c x y t 0

/-- The derivative in the *first angle only*. A common angle change alone
would leave the distance constant. -/
theorem hasDerivAt_dist_sq (x y : ℂ) :
    HasDerivAt (fun u : ℝ => dist (phase u*x) y ^ 2) (-2 * radialDet x y) 0 := by
  let A (u : ℝ) := Real.cos u*x.re - Real.sin u*x.im - y.re
  let B (u : ℝ) := Real.cos u*x.im + Real.sin u*x.re - y.im
  have hA : HasDerivAt A (-x.im) 0 := by
    simpa [A] using (((Real.hasDerivAt_cos 0).mul_const x.re).sub
      ((Real.hasDerivAt_sin 0).mul_const x.im)).sub_const y.re
  have hB : HasDerivAt B x.re 0 := by
    simpa [B] using (((Real.hasDerivAt_cos 0).mul_const x.im).add
      ((Real.hasDerivAt_sin 0).mul_const x.re)).sub_const y.im
  have e : (fun u : ℝ => dist (phase u*x) y ^ 2) = fun u => A u ^ 2 + B u ^ 2 := by
    funext u
    rw [dist_eq_norm, Complex.sq_norm]
    simp only [A, B, phase, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sq]
  rw [e]
  apply ((hA.pow 2).add (hB.pow 2)).congr_deriv
  simp [A, B, radialDet]; ring

/-- A nonzero derivative furnishes a point on *each* strict side in *every*
neighborhood. This is just Fermat's local-extremum theorem applied twice. -/
theorem both_sides_of_hasDerivAt {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t)
    (hd : d ≠ 0) {N : Set ℝ} (hN : N ∈ 𝓝 t) :
    (∃ u ∈ N, f u < f t) ∧ (∃ v ∈ N, f t < f v) := by
  constructor
  · by_contra! h
    have hm : IsLocalMin f t := Filter.mem_of_superset hN h
    exact hd (hm.hasDerivAt_eq_zero hf)
  · by_contra! h
    have hm : IsLocalMax f t := Filter.mem_of_superset hN h
    exact hd (hm.hasDerivAt_eq_zero hf)

/-- At a nonradial unit edge, keep the second endpoint *fixed*, and move
the first endpoint along an arbitrarily short arc across its unit circle. -/
theorem transverse_crosses {x y : ℂ} (hxy : dist x y = 1) (hd : radialDet x y ≠ 0)
    (c : ℂ) (t : ℝ) {N : Set ℝ} (hN : N ∈ 𝓝 t) :
    (∃ u ∈ N, dist (position c x u) (position c y t) < 1) ∧
    (∃ v ∈ N, 1 < dist (position c x v) (position c y t)) := by
  have hn : (fun s : ℝ => t+s) ⁻¹' N ∈ 𝓝 0 := by
    apply (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
    simpa using hN
  obtain ⟨⟨a, ha, hlt⟩, b, hb, hgt⟩ := both_sides_of_hasDerivAt (hasDerivAt_dist_sq x y)
    (mul_ne_zero (by norm_num) hd) hn
  simp only [phase_zero, one_mul, hxy, one_pow] at hlt hgt
  refine ⟨⟨t+a, ha, ?_⟩, t+b, hb, ?_⟩ <;> rw [dist_position_add]
  · nlinarith [(dist_nonneg : 0 ≤ dist (phase a*x) y)]
  · nlinarith [(dist_nonneg : 0 ≤ dist (phase b*x) y)]

end Arc
