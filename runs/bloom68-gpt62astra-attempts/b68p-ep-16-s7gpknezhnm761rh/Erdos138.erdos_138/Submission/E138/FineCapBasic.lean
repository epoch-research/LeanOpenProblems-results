import Submission.E138.FineCommon
import Submission.E138.ModPath
import Submission.E138.Checksum

/-! # The fixed site key for a fine pair -/

namespace E138.FineCap
noncomputable section
open ModPath

variable {m : ℕ}

/-- Number of patches along each axis, fixed independently of the periods and block. -/
def L (P : FinePair m) : ℕ := max 2 ⌈1 / P.radius⌉₊

theorem two_le_L (P : FinePair m) : 2 ≤ L P := le_max_left ..

theorem L_pos (P : FinePair m) : 0 < L P := lt_of_lt_of_le (by decide : 0 < 2) (two_le_L P)

theorem one_div_L_le_radius (P : FinePair m) : 1 / (L P : ℝ) ≤ P.radius := by
  have h : 1 / P.radius ≤ (L P : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right 2 ⌈1 / P.radius⌉₊))
  apply (div_le_iff₀ (by exact_mod_cast L_pos P)).mpr
  simpa only [mul_comm] using (div_le_iff₀ P.radius_pos).mp h

/-- Numerator of the scalar bin width; one quarter leaves strict room below the gap. -/
def c (P : FinePair m) : ℝ := P.bend / (4 * (1 + P.bound))

theorem c_pos (P : FinePair m) : 0 < c P :=
  div_pos P.bend_pos (mul_pos (by norm_num) (by linarith only [P.bound_nonneg]))

theorem c_small (P : FinePair m) : (1 + P.bound) * c P < P.bend / 2 := by
  have h : 0 < 1 + P.bound := by linarith only [P.bound_nonneg]
  calc (1 + P.bound) * c P = P.bend / 4 := by unfold c; field_simp
       _ < _ := by linarith only [P.bend_pos]

/-- Canonical patch, checksum, and half-open scalar bins at the site `y`.
No start, step, or choice of representatives is an argument of this key. -/
def fineKey (P : FinePair m) (k : ℕ) (q : Fin m → ℕ) (y : ℤ) : FineKey m :=
  let K : ℤ := rectifier k
  let Y := point q K y
  let Δ := c P / (maxPeriod q : ℝ)^2
  packKey (coarseCell q (L P) (K*y)) (Checksum.value (Checksum.base k) (site q K y))
    ⌊P.F Y / Δ⌋ ⌊P.G Y / Δ⌋

/-- Equal patches control the distance between the canonical real representatives,
not merely their torus distance. This includes points on a bin wall. -/
theorem norm_sub_le_of_patch_eq (P : FinePair m) {q : Fin m → ℕ} {K x y : ℤ}
    (h : coarseCell q (L P) (K*x) = coarseCell q (L P) (K*y)) :
    ‖point q K x - point q K y‖ ≤ P.radius := by
  have hL : 0 < (L P : ℝ) := by exact_mod_cast L_pos P
  refine (pi_norm_le_iff_of_nonneg P.radius_pos.le).mpr fun j => ?_
  have hj : ⌊(L P : ℝ) * point q K x j⌋ = ⌊(L P : ℝ) * point q K y j⌋ := by
    rw [point_eq_fract, point_eq_fract]; exact congrFun h j
  have hd := Int.abs_sub_lt_one_of_floor_eq_floor hj
  rw [← mul_sub, abs_mul, abs_of_pos hL, mul_comm] at hd
  exact ((le_div_iff₀ hL).mpr hd.le).trans (one_div_L_le_radius P)

end
end E138.FineCap
