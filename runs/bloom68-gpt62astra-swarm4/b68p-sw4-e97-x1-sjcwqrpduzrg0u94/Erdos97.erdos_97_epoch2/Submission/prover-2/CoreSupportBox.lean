import Submission.CoreSupportData

/-! # Signed local sites and rigorous projection bounds on the root box -/
set_option exponentiation.threshold 2048
set_option maxRecDepth 4096
namespace E97Core
noncomputable section
open SupportCert

/-- The site in the local frame of its sector (no rotation). -/
def supportSite (z : Row → ℝ) (b : Row) : ℂ := symm (signI b) (site z (baseVert b))
/-- Dyadic outward normal slope, in the same local frame. -/
def supportEta (b : Row) : ℝ := (m b : ℝ) / (H : ℝ)
/-- Apply the local supporting functional with normal `(1,supportEta b)`. -/
def supportEval (b : Row) (p : ℂ) : ℝ := p.re + supportEta b * p.im

namespace SupportAux

theorem hpK : 0 < (K : ℝ) := by exact_mod_cast K_pos
theorem hpR : 0 < (R : ℝ) := by exact_mod_cast R_pos
theorem hpH : 0 < (H : ℝ) := by norm_num [H]

def sx (b : Row) : ℝ := (xi b : ℝ) / (K : ℝ)
def sy (b : Row) : ℝ := (yi b : ℝ) / (K : ℝ)
def midVal (b c : Row) : ℝ := sx c + supportEta b * sy c

theorem coords_close {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1 / (R : ℝ)) (b : Row) :
    |(supportSite z b).re - sx b| ≤ 1/(R:ℝ) ∧ |(supportSite z b).im - sy b| ≤ 1/(R:ℝ) := by
  constructor
  · exact hx (ix (baseVert b))
  · have hy (v : Vertex) : |height z v - (Y v : ℝ)/(K:ℝ)| ≤ 1/(R:ℝ) := by
      by_cases h : v = 0
      · simp [height, Y, h, hpR.le]
      · simpa [height, Y, h, x0] using hx (iy v)
    have hs : |(signI b : ℝ)| = 1 := by unfold signI; split <;> norm_num
    change |(signI b:ℝ) * height z (baseVert b) - ((signI b * Y (baseVert b) : ℤ):ℝ)/(K:ℝ)| ≤ _
    rw [Int.cast_mul, mul_div_assoc, ← mul_sub, abs_mul, hs, one_mul]
    exact hy _

end SupportAux
open SupportAux

theorem supportEta_bound (b : Row) : |supportEta b| ≤ 36/100000000 := by
  have h : |(m b:ℝ)| * 100000000 ≤ 36 * (H:ℝ) := by exact_mod_cast (bounds b).1
  rw [supportEta, abs_div, abs_of_pos hpH, div_le_iff₀ hpH]
  linarith only [h]

namespace SupportAux

theorem eval_close {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1 / (R : ℝ)) (b c : Row) :
    |supportEval b (supportSite z c) - midVal b c| ≤ 2/(R:ℝ) := by
  obtain ⟨h1,h2⟩ := coords_close hx c
  have hη : |supportEta b| ≤ 1 := (supportEta_bound b).trans (by norm_num)
  have h := mul_le_mul hη h2 (abs_nonneg _) zero_le_one
  unfold supportEval midVal
  rw [show (supportSite z c).re + supportEta b * (supportSite z c).im - (sx c + supportEta b * sy c) =
      ((supportSite z c).re - sx c) + supportEta b * ((supportSite z c).im - sy c) by ring]
  calc _ ≤ _ := abs_add_le _ _
       _ ≤ 2/(R:ℝ) := by rw [abs_mul, show (2:ℝ)/R = 1/R + 1/R by ring]; simpa using add_le_add h1 h

/-- Sharper, asymmetric bounds: the last one already includes the normal times the height.
The extra half-unit of `10⁻¹⁵` between integer tests and these conclusions absorbs the box. -/
theorem sharp {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1 / (R : ℝ)) (b : Row) :
    1/2 - 650/10^15 ≤ (supportSite z b).re ∧ (supportSite z b).re ≤ 1/2 + 632/10^15 ∧
    |(supportSite z b).im| ≤ 179/10^9 ∧ 1/2 - 632/10^15 ≤ supportEval b (supportSite z b) := by
  obtain ⟨_,h1,h2,h3,h4⟩ := bounds b
  have h1' : -((1299:ℝ)*K) ≤ (2*(xi b:ℝ) - K)*10^15 := by exact_mod_cast h1
  have h2' : (2*(xi b:ℝ) - K)*10^15 ≤ 1263*K := by exact_mod_cast h2
  have h3' : |(yi b:ℝ)| * 10^10 ≤ 1789*K := by exact_mod_cast h3
  have h4' : -((1263:ℝ)*K*H) ≤ (2*((xi b:ℝ)*H+(m b:ℝ)*(yi b:ℝ))-(K:ℝ)*H)*10^15 := by
    exact_mod_cast h4
  have lo : 1/2 - 1299/(2*10^15) ≤ sx b := by
    rw [sx, le_div_iff₀ hpK]; linarith only [h1']
  have hi : sx b ≤ 1/2 + 1263/(2*10^15) := by
    rw [sx, div_le_iff₀ hpK]; linarith only [h2']
  have yb : |sy b| ≤ 1789/10^10 := by
    rw [sy, abs_div, abs_of_pos hpK, div_le_iff₀ hpK]; linarith only [h3']
  have mb : 1/2 - 1263/(2*10^15) ≤ midVal b b := by
    rw [show midVal b b = ((xi b:ℝ)*H + (m b:ℝ)*(yi b:ℝ)) / ((K:ℝ)*H) by
      unfold midVal sx sy supportEta; field_simp [hpK.ne', hpH.ne']]
    rw [le_div_iff₀ (mul_pos hpK hpH)]; linarith only [h4']
  have hr : 2/(R:ℝ) ≤ 1/(2*10^15) := by norm_num [R]
  have hr0 : 1/(R:ℝ) ≤ 1/(2*10^15) := by norm_num [R]
  obtain ⟨hx1,hy1⟩ := coords_close hx b
  have hm := (abs_le.mp (eval_close hx b b)).1
  obtain ⟨hxl,hxu⟩ := abs_le.mp hx1
  refine ⟨by linarith only [lo,hxl,hr,hr0], by linarith only [hi,hxu,hr,hr0], ?_, ?_⟩
  · have h := abs_add_le ((supportSite z b).im - sy b) (sy b)
    rw [sub_add_cancel] at h
    linarith only [h,hy1,yb,hr,hr0]
  · linarith only [hm,mb,hr]

end SupportAux

theorem supportSite_bounds {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1/(R:ℝ)) (b : Row) :
    |(supportSite z b).re - 1/2| ≤ 65/100000000000000 ∧
    |(supportSite z b).im| ≤ 179/1000000000 := by
  obtain ⟨h1,h2,h3,_⟩ := SupportAux.sharp hx b
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by norm_num at h3 ⊢; exact h3⟩

end
end E97Core
