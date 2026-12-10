import Submission.CoreNear
import Submission.RotBound

/-! Optional integration with the separately checked three-sector certificate.
    `RotBound.lean` itself is independent of these application definitions. -/
namespace E97Core.RotBound
open scoped ComplexConjugate

private noncomputable def normalFor (b : Row) : ℂ := ⟨1, nearSlope b⟩

private theorem score_near (b : Row) (a : ℂ) (j : ℤ) :
    score (halfStep N) (normalFor b) a j = nearVal b (rot (2*j)*a) := by
  have hh : halfStep N = angle := by norm_num [halfStep, angle]
  rw [hh]
  change (conj (normalFor b) * (rot (2*j)*a)).re = _
  simp [normalFor, nearVal, Complex.mul_re, Complex.mul_im]

/-- Strict exposure against *all* labels on all rotations, from CoreNear's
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
