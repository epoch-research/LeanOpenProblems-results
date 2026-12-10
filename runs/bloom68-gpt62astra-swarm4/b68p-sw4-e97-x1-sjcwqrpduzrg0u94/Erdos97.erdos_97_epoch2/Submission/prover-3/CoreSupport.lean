import Submission.CoreNear
import Submission.CoreRotBound
import Submission.CoreGraphSym

/-!
# Strict exposure in every rotated sector

For each supporting row, convert its real linear functional to the real part of a complex
product. The three-sector estimates then apply to the whole cyclic orbit by `max_three`;
within the supporting row's own orbit, `proj_lt_center` gives strictness. Rotating this
functional by the inverse sector of the vertex exposes every labelled point.
-/

namespace E97Core
open RotationCert GraphSym

private noncomputable def coeff (b : Row) : ℂ := ⟨1, -nearSlope b⟩

private lemma coeff_re (b : Row) (p : ℂ) : (coeff b * p).re = nearVal b p := by
  simp [coeff, nearVal, Complex.mul_re]

private lemma rt_rot (j : ℤ) : rt (Real.pi / N) j = rot (2*j) := by
  simp only [rt, rot, angle, Complex.ofReal_mul, Int.cast_mul, Int.cast_ofNat]
  norm_num only [N, Nat.cast_ofNat, Complex.ofReal_ofNat]

private lemma score (b : Row) (p : ℂ) (j : ℤ) :
    proj (Real.pi / N) (coeff b * p) j = nearVal b (rot (2*j) * p) := by
  rw [proj,rt_rot,← coeff_re]; congr 1; ring

/-- The sector-zero atom is exposed against every other label. -/
private theorem supports_zero {z : Row → ℝ} (hx : ∀ i, |z i-x0 i| ≤ 1/(R:ℝ))
    (b c : Row) (k : ZMod N) (hne : c ≠ b ∨ k ≠ 0) :
    nearVal b (point z (c,k)) < nearVal b (atom z b) := by
  let f := proj (Real.pi / N) (coeff b * atom z c)
  have hf (j : ℤ) : f j = nearVal b (rot (2*j) * atom z c) := score ..
  change nearVal b (rot (2*(k.val:ℤ)) * atom z c) < _
  rw [←hf]
  have fine (j : ℤ) (hj : -1 ≤ j ∧ j ≤ 1) (h : c ≠ b ∨ j ≠ 0) :
      f j < nearVal b (atom z b) := (hf j).trans_lt (near_expose hx b c j hj h)
  have hn : 2 < N := by decide
  by_cases hc : c = b
  · have hk : k ≠ 0 := hne.resolve_left (not_not.mpr hc)
    have hk0 : (k.val:ℤ) % (N:ℤ) ≠ 0 := by
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (ZMod.val_lt k))]
      exact_mod_cast mt (ZMod.val_eq_zero k).mp hk
    have same : (coeff b * atom z c).re = nearVal b (atom z b) := by rw [hc,coeff_re]
    rw [←same]
    exact proj_lt_center hn _ _ hk0
      ((fine 1 (by decide) (Or.inr (by decide))).trans_eq same.symm)
      ((fine (-1) (by decide) (Or.inr (by decide))).trans_eq same.symm)
  · have outside := near_outside hx b c
    have hR : f 2 ≤ f 1 := by rw [hf,hf]; exact outside.2.le
    have hL : f (-2) ≤ f (-1) := by rw [hf,hf]; exact outside.1.le
    exact (max_three hn _ _ hR hL).trans_lt (max_lt
      (fine (-1) (by decide) (Or.inl hc)) (max_lt (fine 0 (by decide) (Or.inl hc))
        (fine 1 (by decide) (Or.inl hc))))

/-- Every labelled point has a real-linear strict exposing functional. -/
theorem strict_support {z : Row → ℝ} (hx : ∀ i, |z i-x0 i| ≤ 1/(R:ℝ))
    (a : Idx) : ∃ L : ℂ →ₗ[ℝ] ℝ, ∀ b : Idx, b ≠ a → L (point z b) < L (point z a) := by
  rcases a with ⟨b,s⟩
  let L := Complex.reLm.comp (LinearMap.mulLeft ℝ (coeff b * rotZ (-s)))
  have hL (c : Row) (r : ZMod N) : L (point z (c,r)) = nearVal b (point z (c, -s+r)) := by
    change ((coeff b * rotZ (-s)) * point z (c,r)).re = _
    rw [mul_assoc, ←point_add, coeff_re]
  refine ⟨L, ?_⟩
  rintro ⟨c,r⟩ hne
  rw [hL,hL,neg_add_cancel]
  have hz : point z (b,0) = atom z b := by change rotZ 0 * _ = _; simp
  rw [hz]
  apply supports_zero hx
  by_cases h : c = b
  · refine Or.inr fun he => hne (Prod.ext h ?_)
    change r = s
    linear_combination he
  · exact Or.inl h

end E97Core
