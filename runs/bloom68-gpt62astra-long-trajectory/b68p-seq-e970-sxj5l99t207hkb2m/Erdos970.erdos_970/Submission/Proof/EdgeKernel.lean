import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # A weighted continuum bound for the interior Buchstab edge

The eligible parameters are at least `2`. The weight stays at one up to
`b = 10/3`, then decays as the inverse fifth power. All ray integrals use
Lebesgue measure on `Set.Ioi` (in particular the upper endpoint is infinite).
-/

namespace Erdos970.Research.Brun.Edge
open MeasureTheory Set
noncomputable section

/-- Break between the constant and power parts of the weight. -/
def b : ℝ := 10 / 3

/-- Weight for the interior parameter. -/
def wt (x : ℝ) : ℝ := (b / max b x) ^ 5

/-- Continuum edge kernel, before applying the weight. -/
def kernel (v : ℝ) : ℝ := (v + 1) / v ^ 2

private theorem b_pos : 0 < b := by norm_num [b]

theorem wt_pos (x : ℝ) : 0 < wt x :=
  pow_pos (div_pos b_pos (b_pos.trans_le (le_max_left b x))) _

private theorem wt_of_le {x : ℝ} (hx : x ≤ b) : wt x = 1 := by
  simp [wt, max_eq_left hx, b_pos.ne']

private theorem wt_of_ge {x : ℝ} (hx : b ≤ x) : wt x = (b / x) ^ 5 := by
  rw [wt, max_eq_right hx]

private theorem power_eqOn {y : ℝ} (hy : b ≤ y) :
    EqOn (fun v => kernel v * wt v)
      (fun v : ℝ => b ^ 5 * (v ^ (-6 : ℝ) + v ^ (-7 : ℝ))) (Ioi y) := by
  intro v hv
  have hvb : b ≤ v := hy.trans (mem_Ioi.mp hv).le
  have hv0 := b_pos.trans_le hvb
  dsimp only
  rw [wt_of_ge hvb, kernel, Real.rpow_neg hv0.le, Real.rpow_neg hv0.le]
  simp only [Real.rpow_ofNat]
  field_simp

private theorem power_integrable {y : ℝ} (hy : b ≤ y) :
    IntegrableOn (fun v => kernel v * wt v) (Ioi y) := by
  have hy0 := b_pos.trans_le hy
  have h₆ := integrableOn_Ioi_rpow_of_lt (by norm_num : (-6 : ℝ) < -1) hy0
  have h₇ := integrableOn_Ioi_rpow_of_lt (by norm_num : (-7 : ℝ) < -1) hy0
  exact IntegrableOn.congr_fun ((h₆.add h₇).const_mul (b ^ 5)) (power_eqOn hy).symm measurableSet_Ioi

/-- The complete power tail, including the contribution of the `1/v²` in the kernel. -/
theorem integral_of_ge {y : ℝ} (hy : b ≤ y) :
    (∫ v in Ioi y, kernel v * wt v) = (b / y) ^ 5 * (1/5 + 1/(6*y)) := by
  have hy0 := b_pos.trans_le hy
  have h₆ := integrableOn_Ioi_rpow_of_lt (by norm_num : (-6 : ℝ) < -1) hy0
  have h₇ := integrableOn_Ioi_rpow_of_lt (by norm_num : (-7 : ℝ) < -1) hy0
  rw [setIntegral_congr_fun measurableSet_Ioi (power_eqOn hy), integral_const_mul,
    integral_add h₆ h₇, integral_Ioi_rpow_of_lt (by norm_num : (-6 : ℝ) < -1) hy0,
    integral_Ioi_rpow_of_lt (by norm_num : (-7 : ℝ) < -1) hy0]
  norm_num
  field_simp

private theorem slab_integrable {y : ℝ} (hy : 0 < y) (hyb : y ≤ b) :
    IntervalIntegrable (fun v => kernel v * wt v) volume y b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hyb]
  intro v hv
  have hv0 := hy.trans_le hv.1
  have hmax := hv0.trans_le (le_max_right b v)
  unfold kernel wt
  fun_prop (disch := positivity)

/-- Integrability on the entire ray (not just on compact truncations). -/
theorem integrableOn {y : ℝ} (hy : 0 < y) : IntegrableOn (fun v => kernel v * wt v) (Ioi y) := by
  rcases le_total b y with h | h
  · exact power_integrable h
  · rw [← Ioc_union_Ioi_eq_Ioi h]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp (slab_integrable hy h)).union
      (power_integrable le_rfl)

/-- Below the break we integrate `1/v + 1/v²` up to `b` and append the power tail. -/
theorem integral_of_le {y : ℝ} (hy : 0 < y) (hyb : y ≤ b) :
    (∫ v in Ioi y, kernel v * wt v) = Real.log (b/y) + 1/y + 1/5 - 5/(6*b) := by
  have hd : ∀ v ∈ uIcc y b, HasDerivAt (fun t : ℝ => Real.log t - t⁻¹) (kernel v * wt v) v := by
    rw [uIcc_of_le hyb]
    intro v hv
    have hv0 := hy.trans_le hv.1
    rw [wt_of_le hv.2, mul_one, kernel]
    rw [show (v + 1) / v ^ 2 = v⁻¹ - -(v ^ 2)⁻¹ by field_simp; ring]
    exact (Real.hasDerivAt_log hv0.ne').sub (hasDerivAt_inv hv0.ne')
  rw [← intervalIntegral.integral_interval_add_Ioi' (slab_integrable hy hyb) (power_integrable le_rfl),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (slab_integrable hy hyb), integral_of_ge le_rfl,
    Real.log_div b_pos.ne' hy.ne', div_self b_pos.ne']
  unfold b
  ring

/-! ## Rational bounds for the logarithmic branch -/

/-- Put `q = (x - 1/x)/2`. The first three terms of `exp q` already majorize
`x`: their excess is `(x - 1)^4 / (8*x²)`. -/
private theorem log_upper {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ (x - x⁻¹)/2 := by
  have hx0 := zero_lt_one.trans_le hx
  let q := (x - x⁻¹)/2
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr ((inv_le_one_of_one_le₀ hx).trans hx)) (by norm_num)
  apply (Real.log_le_iff_le_exp hx0).mpr
  refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg hq)
  have heq : 1 + q + q ^ 2/2 - x = (x-1)^4 / (8*x^2) := by
    dsimp [q]
    field_simp
    ring
  exact sub_nonneg.mp (heq.symm ▸ (by positivity : 0 ≤ (x-1)^4 / (8*x^2)))

/-- After bounding `log (b/y)` by `log_upper`, the whole tail has this
rational upper bound. Use the same expression over `ℝ` and over `ℚ`. -/
private def majorant {K : Type*} [Field K] (y : K) : K :=
  8 / (3*y) - (3*y + 1)/20

private theorem integral_le_majorant {y : ℝ} (hy : 0 < y) (hyb : y ≤ b) :
    (∫ v in Ioi y, kernel v * wt v) ≤ majorant y := by
  rw [integral_of_le hy hyb]
  have hl := log_upper ((one_le_div₀ hy).2 hyb)
  calc
    _ ≤ (b/y - (b/y)⁻¹)/2 + 1/y + 1/5 - 5/(6*b) := by linarith only [hl]
    _ = majorant y := by unfold b majorant; field_simp; ring

private theorem majorant_anti {a y : ℝ} (ha : 0 < a) (hay : a ≤ y) :
    majorant y ≤ majorant a := by
  unfold majorant
  apply sub_le_sub
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  · linarith

/-- On a cell `[a, a+1/72]` the numerator of the ratio is largest at the
left endpoint and the weight is smallest at the right. The compact range
`[3,b]` needs no subdivision (the weight there is constant); these 72 cells
cover `[b,b+1]`. -/
private theorem mesh_rat : ∀ i : Fin 72,
    let a : ℚ := 10/3 + (i.val : ℚ)/72
    majorant (a-1) ≤ 99/100 * ((10/3) / (a + 1/72)) ^ 5 := by
  decide +kernel

private theorem mesh_real (i : Fin 72) :
    let a : ℝ := b + (i.val : ℝ)/72
    majorant (a-1) ≤ 99/100 * (b / (a + 1/72)) ^ 5 := by
  have h := (Rat.cast_le (K := ℝ)).2 (mesh_rat i)
  simpa [b, majorant] using h

private theorem middle_bound {s : ℝ} (hbs : b ≤ s) (hs : s < b+1) :
    majorant (s-1) ≤ 99/100 * wt s := by
  let z := 72 * (s-b)
  have hz0 : 0 ≤ z := mul_nonneg (by norm_num) (sub_nonneg.mpr hbs)
  have hz72 : z < 72 := by dsimp [z]; linarith
  let i : Fin 72 := ⟨⌊z⌋₊, (Nat.floor_lt hz0).2 (by exact_mod_cast hz72)⟩
  let a := b + (i.val : ℝ)/72
  have ha : 0 < a-1 := by
    dsimp only [a, b]
    linarith only [Nat.cast_nonneg (α := ℝ) i.val]
  have hleft : a ≤ s := by
    have h : (i.val : ℝ) ≤ z := Nat.floor_le hz0
    dsimp only [a]; dsimp only [z] at h
    linarith only [h]
  have hright : s ≤ a + 1/72 := by
    have h : z < (i.val : ℝ) + 1 := Nat.lt_floor_add_one z
    dsimp only [a]; dsimp only [z] at h
    linarith only [h]
  rw [wt_of_ge hbs]
  calc
    _ ≤ majorant (a-1) := majorant_anti ha (by linarith only [hleft])
    _ ≤ 99/100 * (b / (a + 1/72))^5 := mesh_real i
    _ ≤ _ := by
      have hs0 := b_pos.trans_le hbs
      have hq := div_le_div_of_nonneg_left b_pos.le hs0 hright
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg b_pos.le (hs0.le.trans hright)) hq 5) (by norm_num)

/-- On the power branch both factors in the tail-to-weight ratio are
bounded by their values at `y = b`. -/
private theorem tail_bound {y : ℝ} (hy : b ≤ y) :
    (∫ v in Ioi y, kernel v * wt v) ≤ 99/100 * wt (y+1) := by
  have hy0 := b_pos.trans_le hy
  have hs0 : 0 < y+1 := by linarith
  have hr : (y+1)/y ≤ 13/10 := by
    apply (div_le_iff₀ hy0).2
    dsimp [b] at hy
    linarith
  have ht : (1:ℝ)/5 + 1/(6*y) ≤ 1/4 := by
    have hy6 : (20:ℝ) ≤ 6*y := by dsimp [b] at hy; linarith
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 20) hy6]
  have hratio : ((y+1)/y)^5 * (1/5 + 1/(6*y)) ≤ 99/100 := calc
    _ ≤ (13/10)^5 * (1/4) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hr 5) ht (by positivity) (by norm_num)
    _ ≤ _ := by norm_num
  rw [integral_of_ge hy, wt_of_ge (by linarith : b ≤ y+1)]
  calc
    _ = ((y+1)/y)^5 * (1/5 + 1/(6*y)) * (b/(y+1))^5 := by
      rw [show b/y = (y+1)/y * (b/(y+1)) by field_simp, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (pow_nonneg (div_nonneg b_pos.le hs0.le) _)

/-- Uniform contraction on the eligible interior ray, with factor `99/100 < 1`. -/
theorem contraction {s : ℝ} (hs : 2 ≤ s) :
    (∫ v in Ioi (max 2 (s-1)), kernel v * wt v) ≤ (99/100) * wt s := by
  by_cases hsb : s ≤ b
  · let y := max 2 (s-1)
    have hy₂ : 2 ≤ y := le_max_left ..
    have hyb : y ≤ b := max_le (hs.trans hsb) (by linarith)
    rw [wt_of_le hsb, mul_one]
    calc
      _ ≤ majorant y := integral_le_majorant (by linarith) hyb
      _ ≤ majorant 2 := majorant_anti (by norm_num) hy₂
      _ ≤ 99/100 := by norm_num [majorant]
  · have hbs := (lt_of_not_ge hsb).le
    have hb3 : 3 ≤ b := by norm_num [b]
    rw [max_eq_right (by linarith : 2 ≤ s-1)]
    by_cases htail : b ≤ s-1
    · simpa only [sub_add_cancel] using tail_bound htail
    · exact (integral_le_majorant (by linarith) (lt_of_not_ge htail).le).trans
        (middle_bound hbs (by linarith))

end
end Erdos970.Research.Brun.Edge
