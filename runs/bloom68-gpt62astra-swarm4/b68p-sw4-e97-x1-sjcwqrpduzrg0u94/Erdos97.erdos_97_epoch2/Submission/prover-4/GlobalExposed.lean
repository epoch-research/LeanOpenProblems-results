import Submission.NearCert
import Submission.BarGraphSym
import Submission.GlobalExposedRot

/-! # Strict support throughout the rotation orbit

The boundary inequalities in `NearCert` extend three-sector exposure to every sector.
Pulling the resulting linear functional back by an inverse rotation exposes any index.
-/
namespace E97Core.RotBound
open scoped ComplexConjugate

private noncomputable def normalFor (b : Row) : ℂ := ⟨1, nearSlope b⟩

private theorem score_near (b : Row) (a : ℂ) (j : ℤ) :
    score (halfStep N) (normalFor b) a j = nearVal b (rot (2*j)*a) := by
  have hh : halfStep N = angle := by norm_num [halfStep, angle]
  rw [hh]
  change (conj (normalFor b) * (rot (2*j)*a)).re = _
  simp [normalFor, nearVal, Complex.mul_re, Complex.mul_im]

/-- Strict exposure against *all* labels on all rotations, from NearCert's
    comparisons at the three central and two immediately adjacent sectors. -/
theorem near_expose_all {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1/(R:ℝ))
    (b c : Row) (k : ZMod N) (hne : c ≠ b ∨ k ≠ 0) :
    nearVal b (point z (c,k)) < nearVal b (atom z b) := by
  change nearVal b (rot (2*(k.val:ℤ))*atom z c) < _
  rw [← score_near]
  have local_lt (j : ℤ) (hj : -1 ≤ j ∧ j ≤ 1) (hd : c ≠ b ∨ j ≠ 0) :
      score (halfStep N) (normalFor b) (atom z c) j < nearVal b (atom z b) := by
    rw [score_near]; exact near_expose hx b c j hj hd
  by_cases hf : 2 ≤ |k.valMinAbs|
  · have ⟨hl,hr⟩ := near_outside hx b c
    have bl : score (halfStep N) (normalFor b) (atom z c) (-2) <
        score (halfStep N) (normalFor b) (atom z c) (-1) := by
      simpa only [score_near, show (2:ℤ)*(-2) = -4 by decide,
        show (2:ℤ)*(-1) = -2 by decide] using hl
    have br : score (halfStep N) (normalFor b) (atom z c) 2 <
        score (halfStep N) (normalFor b) (atom z c) 1 := by
      simpa only [score_near, show (2:ℤ)*2 = 4 by decide, mul_one] using hr
    rcases lt_endpoint_of_boundaries bl br k hf with he|he
    · exact he.trans (local_lt (-1) (by decide) (Or.inr (by decide)))
    · exact he.trans (local_lt 1 (by decide) (Or.inr (by decide)))
  · rw [score_centered]
    have hb := abs_lt.mp (lt_of_not_ge hf)
    exact local_lt _ ⟨by omega, by omega⟩ (hne.imp_right (fun hn h => hn ((ZMod.valMinAbs_eq_zero k).mp h)))

end E97Core.RotBound

namespace E97Core

/-- Every labelled point is strictly exposed, uniformly on the closed coordinate box. -/
theorem strict_support {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1 / (R : ℝ)) :
    ∀ i : Idx, ∃ L : ℂ →ₗ[ℝ] ℝ, ∀ j : Idx, j ≠ i → L (point z j) < L (point z i) := by
  rintro ⟨b, r⟩
  let L : ℂ →ₗ[ℝ] ℝ := Complex.reLm + nearSlope b • Complex.imLm
  refine ⟨L.comp (LinearMap.mulLeft ℝ (rotZ (-r))), ?_⟩
  rintro ⟨c, s⟩ hj
  have hne : c ≠ b ∨ -r + s ≠ 0 := by
    by_cases hc : c = b
    · right
      intro he
      apply hj
      have he' := congrArg (fun k : ZMod N => r + k) he
      exact Prod.ext hc (by simpa only [← add_assoc, add_neg_cancel, zero_add, add_zero] using he')
    · exact Or.inl hc
  have h0 : point z (b, 0) = atom z b := by
    change rotZ 0 * atom z b = atom z b
    rw [rotZ_zero, one_mul]
  change nearVal b (rotZ (-r) * point z (c,s)) < nearVal b (rotZ (-r) * point z (b,r))
  rw [← point_add, ← point_add, neg_add_cancel, h0]
  exact RotBound.near_expose_all hx b c (-r + s) hne

end E97Core
