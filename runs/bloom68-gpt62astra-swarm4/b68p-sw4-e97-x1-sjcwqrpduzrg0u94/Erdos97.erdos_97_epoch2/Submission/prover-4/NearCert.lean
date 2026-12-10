import Submission.NearCertChecks
import Submission.NearCertRound
import Submission.NearCertChain

/-! # Strict exposure in the three central sectors

For each base row the rational normal is `(1, nearMI b / K)`. The result is
uniform throughout the closed root box; neither the exact equations nor
an existence assumption on a root is needed. The two comparisons at the
outside boundary certify that a rotation maximum may be sought in just the
three sectors `-1, 0, 1` (using unimodality of a regular rotation orbit).
-/
namespace E97Core
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Integer numerator of the second component of the exposing normal. -/
def nearMI (b : Row) : ℤ := Near.slopeI b
noncomputable def nearSlope (b : Row) : ℝ := (nearMI b:ℝ)/(K:ℝ)
noncomputable def nearVal (b : Row) (p : ℂ) : ℝ := p.re + nearSlope b*p.im

private theorem posK : 0 < (K:ℝ) := by exact_mod_cast K_pos
private theorem posR : 0 < (R:ℝ) := by exact_mod_cast R_pos

/-- In particular all the chosen normals lie close to the positive real axis. -/
theorem nearSlope_small (b : Row) : |nearSlope b| ≤ 1/250000 := by
  rw [nearSlope, abs_div, abs_of_pos posK, div_le_div_iff₀ posK (by norm_num), one_mul]
  exact_mod_cast (Near.witnesses b).2.1

namespace Near
private noncomputable def shifted (z : Row → ℝ) (k : ℤ) (c : Row) : ℂ := rot (2*k)*atom z c
private theorem shift_zero (z : Row → ℝ) (c : Row) : shifted z 0 c = atom z c := by
  simp [shifted,rot_nil]

private theorem mid_score (b c : Row) (k : ℤ) :
    nearVal b (asC (chartI k c)) = (scoreI b k c:ℝ)/(K:ℝ)^2 := by
  simp only [nearVal,nearSlope,nearMI,asC,scoreI,Int.cast_add,Int.cast_mul]
  field_simp [posK.ne']

private theorem val_close (b : Row) (p q : ℂ) (h : ‖p-q‖ ≤ 1000/(R:ℝ)) :
    |nearVal b p - nearVal b q| ≤ 2000/(R:ℝ) := by
  have hm : |nearSlope b| ≤ 1 := (nearSlope_small b).trans (by norm_num)
  have he : nearVal b p-nearVal b q = (p-q).re+nearSlope b*(p-q).im := by
    simp only [nearVal,Complex.sub_re,Complex.sub_im]; ring
  rw [he]
  calc
    _ ≤ |(p-q).re| + |nearSlope b * (p-q).im| := abs_add_le ..
    _ = |(p-q).re| + |nearSlope b| * |(p-q).im| := by rw [abs_mul]
    _ ≤ 1000/(R:ℝ) + 1*(1000/(R:ℝ)) := add_le_add ((Complex.abs_re_le_norm _).trans h)
      (mul_le_mul hm ((Complex.abs_im_le_norm _).trans h) (abs_nonneg _) zero_le_one)
    _ = _ := by ring

private theorem checked {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1/(R:ℝ))
    {b c d : Row} {k j : ℤ} (h : Gap b k c j d) (hk : -2 ≤ k ∧ k ≤ 2)
    (hj : -2 ≤ j ∧ j ≤ 2) : nearVal b (shifted z k c) < nearVal b (shifted z j d) := by
  have v1 := val_close b (shifted z k c) _ (chart_err hx c k hk (centerSmall c))
  have v2 := val_close b (shifted z j d) _ (chart_err hx d j hj (centerSmall d))
  rw [mid_score] at v1 v2
  have hg : (20000:ℝ)*(K:ℝ)^2 < ((scoreI b j d:ℝ) - (scoreI b k c:ℝ))*(R:ℝ) := by
    exact_mod_cast h
  have diff : 20000/(R:ℝ) < (scoreI b j d:ℝ)/(K:ℝ)^2 - (scoreI b k c:ℝ)/(K:ℝ)^2 := by
    rw [← sub_div, div_lt_div_iff₀ posR (sq_pos_of_pos posK)]; exact hg
  have h1 := (abs_le.mp v1).2
  have h2 := (abs_le.mp v2).1
  have e : 4000/(R:ℝ) ≤ 20000/(R:ℝ) := div_le_div_of_nonneg_right (by norm_num) posR.le
  simp only [div_eq_mul_inv] at e diff h1 h2
  linarith only [h1,h2,e,diff]

private theorem central {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1/(R:ℝ))
    (b c : Row) (hc : c ≠ b) : nearVal b (atom z c) < nearVal b (atom z b) := by
  let p := fun i : Row => atom z (order i)
  let m := fun i : Row => nearSlope (order i)
  have mono : StrictMono m := Fin.strictMono_iff_lt_succ.mpr fun i =>
    div_lt_div_of_pos_right (by exact_mod_cast (consecutive i).1) posK
  have adj (i : Fin 336) :
      (p i.succ).re + m i.castSucc*(p i.succ).im < (p i.castSucc).re + m i.castSucc*(p i.castSucc).im ∧
      (p i.castSucc).re + m i.succ*(p i.castSucc).im < (p i.succ).re + m i.succ*(p i.succ).im := by
    rcases (consecutive i).2 with ⟨hl,hr⟩
    have a := checked hx hl (by decide) (by decide)
    have e := checked hx hr (by decide) (by decide)
    simpa only [shift_zero, nearVal, p, m] using And.intro a e
  have hr : rank c ≠ rank b := by
    intro he
    apply hc
    simpa only [(witnesses c).1,(witnesses b).1] using (congrArg Near.order he)
  simpa only [nearVal,p,m,(witnesses b).1,(witnesses c).1] using
    chain_support p m mono adj (rank b) (rank c) hr

private theorem central_le {z : Row → ℝ} (hx : ∀ i, |z i-x0 i| ≤ 1/(R:ℝ))
    (b c : Row) : nearVal b (atom z c) ≤ nearVal b (atom z b) := by
  rcases eq_or_ne c b with rfl|h
  · rfl
  · exact (central hx b c h).le

private theorem between {p q : ℂ} (b : Row)
    (lo : nearVal 336 p < nearVal 336 q) (hi : nearVal 165 p < nearVal 165 q) :
    nearVal b p < nearVal b q := by
  have lower : nearSlope 336 ≤ nearSlope b :=
    div_le_div_of_nonneg_right (by exact_mod_cast (witnesses b).2.2.1) posK.le
  have upper : nearSlope b ≤ nearSlope 165 :=
    div_le_div_of_nonneg_right (by exact_mod_cast (witnesses b).2.2.2) posK.le
  unfold nearVal at *
  rcases le_total p.im q.im with h|h
  · have e := mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr h)
    linarith only [e,lo]
  · have e := mul_nonneg (sub_nonneg.mpr upper) (sub_nonneg.mpr h)
    linarith only [e,hi]

private theorem mix_checked {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1/(R:ℝ))
    (b : Row) {c d : Row} {k j : ℤ} (h : Gap 336 k c j d ∧ Gap 165 k c j d)
    (hk : -2 ≤ k ∧ k ≤ 2) (hj : -2 ≤ j ∧ j ≤ 2) :
    nearVal b (shifted z k c) < nearVal b (shifted z j d) :=
  between b (checked hx h.1 hk hj) (checked hx h.2 hk hj)
end Near

open Near in
/-- Strict support against every other labelled point in sectors `-1,0,1`. -/
theorem near_expose {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1/(R:ℝ))
    (b c : Row) (k : ℤ) (hk : -1 ≤ k ∧ k ≤ 1) (hne : c ≠ b ∨ k ≠ 0) :
    nearVal b (rot (2*k)*atom z c) < nearVal b (atom z b) := by
  change nearVal b (shifted z k c) < _
  rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl|rfl|rfl
  · have h := mix_checked hx b (left0 c) (by decide) (by decide)
    rw [shift_zero] at h
    exact h.trans_le (central_le hx b 336)
  · rw [shift_zero]
    exact central hx b c (hne.resolve_right (by simp))
  · have h := mix_checked hx b (right0 c) (by decide) (by decide)
    rw [shift_zero] at h
    exact h.trans_le (central_le hx b 165)

open Near in
/-- The two bounding sectors already beat their next outward translates. -/
theorem near_outside {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1/(R:ℝ)) (b c : Row) :
    nearVal b (rot (-4)*atom z c) < nearVal b (rot (-2)*atom z c) ∧
    nearVal b (rot 4*atom z c) < nearVal b (rot 2*atom z c) := by
  have hl := mix_checked hx b (left1 c) (by decide) (by decide)
  have hr := mix_checked hx b (right1 c) (by decide) (by decide)
  simpa only [shifted, show (2:ℤ)*(-2) = -4 by decide, show (2:ℤ)*(-1) = -2 by decide,
    show (2:ℤ)*2 = 4 by decide, mul_one] using And.intro hl hr

end E97Core
