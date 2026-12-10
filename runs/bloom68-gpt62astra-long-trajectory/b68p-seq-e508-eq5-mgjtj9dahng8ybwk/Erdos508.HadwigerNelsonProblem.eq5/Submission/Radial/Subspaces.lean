import Submission.Radial.Basic
import Submission.Radial.SubspLines

/-!
# Continuous/singular splitting and rotation-fixed vectors

* `Action.cProj`, `Action.sProj`, `Action.cProj_add_sProj`, `Action.coeff_split` give
  the equivariant Hilbert-space splitting for an abelian translation group.
* `realLine T` restricts `T` to translations by real numbers in `ℂ`.
* `sProj_rotation_fixed_line_singular` says that the plane-singular projection of a
  rotation-fixed vector is still rotation-fixed and is singular for `realLine T`.

For the last result, a rotation carries the projection for the real axis to the
projection for its rotated line. On the plane-singular space the components from
transverse directions are orthogonal. Testing arbitrarily many distinct integer slopes
forces their common projection norm to vanish. Neither measurability nor separability
is used, and no group law or continuity in the rotation parameter is needed.
-/

namespace Erdos508.Radial

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def slopeVector (n : ℕ) : ℂ := ⟨1, n⟩

private theorem slopeVector_ne_zero (n : ℕ) : slopeVector n ≠ 0 := by
  intro h
  exact one_ne_zero (α := ℝ) (congrArg Complex.re h)

/-- A countable supply of unit directions, no two parallel. -/
private def slopeDirection (n : ℕ) : Circle :=
  ⟨NormedSpace.normalize (slopeVector n),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (slopeVector_ne_zero n))⟩

private theorem slopeDirection_transverse {i j : ℕ} (hij : i ≠ j) :
    (slopeDirection i : ℂ).re * (slopeDirection j : ℂ).im -
      (slopeDirection i : ℂ).im * (slopeDirection j : ℂ).re ≠ 0 := by
  let a (n : ℕ) := ‖slopeVector n‖⁻¹
  have ha (n : ℕ) : a n ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (slopeVector_ne_zero n))
  simp only [slopeDirection, NormedSpace.normalize, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  change a i * 1 * (a j * j) - a i * i * (a j * 1) ≠ 0
  rw [show a i * 1 * (a j * j) - a i * i * (a j * 1) = a i * a j * ((j : ℝ) - i) by ring]
  exact mul_ne_zero (mul_ne_zero (ha i) (ha j)) (sub_ne_zero.mpr (by exact_mod_cast hij.symm))

/-- Finite projection energy: expand `‖h - ∑ i, w i‖² ≥ 0`. Kept in unnormalized
form so that the zero-component case requires no division. -/
private theorem finite_component_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : H) (w : ι → H) (q : ℝ) (hw : ∀ i j, inner ℝ (w i) (w j) = if i = j then q else 0)
    (hh : ∀ i, inner ℝ (w i) h = q) : (Fintype.card ι : ℝ) * q ≤ ‖h‖ ^ 2 := by
  have hh' (i : ι) : inner ℝ h (w i) = q := (real_inner_comm _ _).trans (hh i)
  have hp := real_inner_self_nonneg (x := h - ∑ i, w i)
  simp only [inner_sub_left, inner_sub_right, sum_inner, inner_sum, hw, hh, hh',
    Fintype.sum_ite_eq', sub_self, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, real_inner_self_eq_norm_sq, sub_zero, sub_nonneg] at hp
  exact hp

section Rotations

variable (T : Action ℂ H) (rot : Circle → H ≃ₗᵢ[ℝ] H)
variable (hrot : ∀ (u : Circle) (z : ℂ) (v : H), rot u (T.op z v) = T.op ((u : ℂ) * z) (rot u v))
include hrot

/-- A rotation-fixed vector's coefficient is given by the real-axis profile at the norm. -/
theorem coeff_eq_realLine_norm_of_rotation_fixed {h : H} (hfix : ∀ u, rot u h = h) (z : ℂ) :
    inner ℝ h (T.op z h) = inner ℝ h ((realLine T).op ‖z‖ h) := by
  obtain ⟨c, hc, hcz⟩ := Complex.exists_norm_mul_eq_self z
  let u : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩
  have e := (rot u).inner_map_map h (T.op (‖z‖ : ℂ) h)
  rwa [hrot, hfix, show (u : ℂ) * ‖z‖ = z from hcz] at e

variable [CompleteSpace H]

theorem cProj_rotate (u : Circle) (v : H) : T.cProj (rot u v) = rot u (T.cProj v) :=
  T.cProj_intertwine T (rot u) (Homeomorph.mulLeft₀ (u : ℂ) u.coe_ne_zero) (hrot u) v

theorem sProj_rotate (u : Circle) (v : H) : T.sProj (rot u v) = rot u (T.sProj v) := by
  rw [T.sProj_apply, T.sProj_apply, map_sub, cProj_rotate T rot hrot]

/-- Projecting on the rotated line intertwines with projecting on the real line. -/
theorem line_cProj_rotate (u : Circle) (v : H) :
    (lineAction T u).cProj (rot u v) = rot u ((realLine T).cProj v) :=
  (realLine T).cProj_intertwine (lineAction T u) (rot u) (Homeomorph.refl ℝ)
    (fun t w => hrot u (t : ℂ) w) v

theorem sProj_rotation_fixed {h : H} (hfix : ∀ u, rot u h = h) (u : Circle) :
    rot u (T.sProj h) = T.sProj h := by rw [← sProj_rotate T rot hrot, hfix]

/-- A plane-singular, rotation-fixed vector is singular on the real line. -/
theorem isSVec_realLine_of_rotation_fixed {h : H} (hs : IsSVec T h) (hfix : ∀ u, rot u h = h) :
    IsSVec (realLine T) h := by
  apply ((realLine T).cProj_eq_zero_iff h).mp
  by_contra hne
  let q := ‖(realLine T).cProj h‖ ^ 2
  have hq : 0 < q := pow_pos (norm_pos_iff.mpr hne) _
  let w (i : ℕ) := (lineAction T (slopeDirection i)).cProj h
  have hn (i : ℕ) : ‖w i‖ ^ 2 = q := by
    have e := line_cProj_rotate T rot hrot (slopeDirection i) h
    rw [hfix] at e
    change ‖(lineAction T (slopeDirection i)).cProj h‖ ^ 2 = _
    rw [e, (rot _).norm_map]
  obtain ⟨n, hlt⟩ := exists_lt_nsmul hq (‖h‖ ^ 2)
  have hbound : (n : ℝ) * q ≤ ‖h‖ ^ 2 := by
    rw [← Fintype.card_fin n]
    apply finite_component_bound h (fun i : Fin n => w i.val) q
    · intro i j
      split_ifs with hij
      · subst j; rw [real_inner_self_eq_norm_sq, hn]
      · exact inner_line_cProj_eq_zero T (slopeDirection_transverse (fun e => hij (Fin.ext e))) h hs
    · intro i
      exact ((lineAction T (slopeDirection i.val)).inner_cProj_eq_norm_sq h).trans (hn i.val)
  exact hlt.not_ge (by simpa only [nsmul_eq_mul] using hbound)

/-- The radial splitting result, for the canonical `sProj` of an arbitrary rotation-fixed vector. -/
theorem sProj_rotation_fixed_line_singular {h : H} (hfix : ∀ u, rot u h = h) :
    (∀ u, rot u (T.sProj h) = T.sProj h) ∧ IsSVec (realLine T) (T.sProj h) := by
  have hsf := sProj_rotation_fixed T rot hrot hfix
  exact ⟨hsf, isSVec_realLine_of_rotation_fixed T rot hrot (T.isSVec_sProj _) hsf⟩

end Rotations
end
end Erdos508.Radial
