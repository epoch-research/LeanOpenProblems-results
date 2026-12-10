import Submission.AlgBlock
import Submission.AlgParams

/-!
# Local squared-distance rows for the threefold configuration

The principal interfaces are `rCenter_row`, `rLeaf_row`, `kHub_row`, `kNonpin_row`,
and `kPin_hit`. The two same-orbit targets always use `own_w`, `own_wc`.
For the carrier, the indices are exactly those of `factor k a`. All these lemmas are
local: they do not need labels, order certificates, distinctness, or positive scale.
-/

namespace E97Cert
open Complex (normSq)

/-- After clearing the two positive circle denominators, an opposite-hand hit is
one scalar quadratic in the target parameter. -/
theorem zz_opposite_diff (b v : ℝ) :
    (normSq (star (zz b) - w*zz v) - 3*normSq (zz b)) * (1+b^2) * (1+v^2) =
      -3*((1-d*b)*v^2 + 2*b*v + b^2 - d*b) := by
  rw [Complex.normSq_sub, normSq_star, Complex.normSq_mul, normSq_w, one_mul, normSq_zz,
    normSq_zz]
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, zz, w]
  field_simp [show (1+b^2) ≠ 0 by positivity, show (1+v^2) ≠ 0 by positivity]
  ring_nf
  simp only [d_sq, show d^3 = 3*d by rw [pow_succ, d_sq]]
  ring

private theorem mirror_chord (p q : ℂ) : normSq (star p - star q) = normSq (p-q) := by
  rw [← star_sub, normSq_star]

private theorem mirror_w (p q : ℂ) : normSq (star p - wc*star q) = normSq (p-w*q) := by
  simpa only [star_mul, star_w, mul_comm (star q) wc] using mirror_chord p (w*q)

private theorem mirror_wc (p q : ℂ) : normSq (star p - w*star q) = normSq (p-wc*q) := by
  simpa only [star_mul, star_wc, mul_comm (star q) w] using mirror_chord p (wc*q)

private theorem zz_star_hit_wc (v : ℝ) : normSq (star (zz v) - wc) = 3*normSq (star (zz v)) := by
  rw [← star_w, mirror_chord, normSq_star, zz_hit_w]

/-- The conjugate ordinary factor's opposite-hand witness selected by `ii`. -/
theorem zz_star_hit_ii (b : ℝ) (hb : 0 < b ∧ b ≤ 1/8) :
    normSq (star (zz b) - w*zz (ii b)) = 3*normSq (star (zz b)) := by
  have h := zz_opposite_diff b (ii b)
  rw [ii_poly b hb, mul_zero] at h
  rw [normSq_star]
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (by positivity))).resolve_right (by positivity))

/-- The reflection of the previous arrow. -/
theorem zz_hit_star_ii (b : ℝ) (hb : 0 < b ∧ b ≤ 1/8) :
    normSq (zz b - wc*star (zz (ii b))) = 3*normSq (zz b) := by
  simpa only [star_star, normSq_star] using (mirror_w (star (zz b)) (zz (ii b))).trans
    (zz_star_hit_ii b hb)

/-- The common hub radius can also be written using the ordinary `s` factor. -/
theorem kHub_radius (k : ℕ) : 3*normSq (factor k 1) = 3/(1+(tt k)^2) := by
  change 3*normSq (zz (ss k)) = _
  rw [normSq_zz, mul_div_assoc, ss_ratio]
  field_simp [show 1+(tt k)^2 ≠ 0 by positivity, show d ≠ 0 by linarith only [three_halves_lt_d]]
  ring

/-- Local mixed hub row, in target order (2,5,1,4) of the verifier. -/
theorem kHub_row (k : ℕ) :
    normSq (1 - w*factor k 2)  = 3/(1+(tt k)^2) ∧
    normSq (1 - wc*factor k 5) = 3/(1+(tt k)^2) ∧
    normSq (1 - wc*factor k 1) = 3/(1+(tt k)^2) ∧
    normSq (1 - w*factor k 4)  = 3/(1+(tt k)^2) := by
  have h₂ : normSq (1-w*zz (tt k)) = 3/(1+(tt k)^2) := by rw [normSq_one_sub_w_mul, zz_hit_wc]
  have h₁ : normSq (1-wc*zz (ss k)) = 3/(1+(tt k)^2) := by
    rw [normSq_one_sub_wc_mul, zz_hit_w]; exact kHub_radius k
  refine ⟨h₂, ?_, h₁, ?_⟩
  · simpa only [star_one, factor] using (mirror_w 1 (zz (tt k))).trans h₂
  · simpa only [star_one, factor] using (mirror_wc 1 (zz (ss k))).trans h₁

private theorem negFactor_row (b : ℝ) (hb : 0 < b ∧ b ≤ 1/8) :
    normSq (star (zz b) - wc) = 3*normSq (star (zz b)) ∧
    normSq (star (zz b) - w*zz (ii b)) = 3*normSq (star (zz b)) :=
  ⟨zz_star_hit_wc b, zz_star_hit_ii b hb⟩

/-- The `t` type hits rotated 1 and rotated type 6, besides its own two mates. -/
theorem kNonpin2_row (k : ℕ) :
    normSq (factor k 2 - w) = 3*normSq (factor k 2) ∧
    normSq (factor k 2 - wc*factor k 6) = 3*normSq (factor k 2) :=
  ⟨zz_hit_w _, zz_hit_star_ii _ ⟨(tt_bounds k).1, (tt_bounds k).2.trans (by norm_num)⟩⟩

theorem kNonpin4_row (k : ℕ) :
    normSq (factor k 4 - wc) = 3*normSq (factor k 4) ∧
    normSq (factor k 4 - w*factor k 7) = 3*normSq (factor k 4) :=
  negFactor_row _ ⟨(ss_bounds k).1, (ss_bounds k).2.trans (by norm_num)⟩

theorem kNonpin5_row (k : ℕ) :
    normSq (factor k 5 - wc) = 3*normSq (factor k 5) ∧
    normSq (factor k 5 - w*factor k 3) = 3*normSq (factor k 5) :=
  negFactor_row _ ⟨(tt_bounds k).1, (tt_bounds k).2.trans (by norm_num)⟩

theorem kNonpin6_row (k : ℕ) :
    normSq (factor k 6 - wc) = 3*normSq (factor k 6) ∧
    normSq (factor k 6 - w*factor k 8) = 3*normSq (factor k 6) :=
  negFactor_row _ ⟨(ii_tt_bounds k).1, (ii_tt_bounds k).2.trans (by norm_num)⟩

/-- The two non-mate targets of any nonpin row, selected by its type. -/
theorem kNonpin_row (k a : ℕ) (ha : a=2 ∨ a=4 ∨ a=5 ∨ a=6) :
    normSq (factor k a - (if a=2 then w else wc)) = 3*normSq (factor k a) ∧
    normSq (factor k a - (if a=2 then wc else w) *
      factor k (if a=2 then 6 else if a=4 then 7 else if a=5 then 3 else 8)) =
      3*normSq (factor k a) := by
  rcases ha with rfl | rfl | rfl | rfl
  · exact kNonpin2_row k
  · exact kNonpin4_row k
  · exact kNonpin5_row k
  · exact kNonpin6_row k

/-- All four pin factors are ordinary, not reflected. -/
theorem kPin_ordinary (k a : ℕ) (ha : a=1 ∨ a=3 ∨ a=7 ∨ a=8) : ∃ v : ℝ, factor k a = zz v := by
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨ss k, rfl⟩
  · exact ⟨ii (tt k), rfl⟩
  · exact ⟨ii (ss k), rfl⟩
  · exact ⟨ii (ii (tt k)), rfl⟩

/-- This arrow can be used at any small site, not just the leaf carrying `k`. -/
theorem kPin_hit (k a : ℕ) (ha : a=1 ∨ a=3 ∨ a=7 ∨ a=8) :
    normSq (factor k a-w) = 3*normSq (factor k a) := by
  obtain ⟨v,h⟩ := kPin_ordinary k a ha
  rw [h, zz_hit_w]

end E97Cert
