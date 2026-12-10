import Submission.R970.FlowMertens6
import Submission.R970.FlowGain6

namespace Flow6
open Finset
noncomputable section

private theorem wt_nn (p : ℕ) : 0 ≤ wt p := by unfold wt; positivity

private theorem inner_error {C b Y : ℝ} (hC : 0 ≤ C) (hM : MassError C) (hb : 0 < b) (hbY : b ≤ Y) :
    |(∑ q ∈ band b ((Y+b)/2), wt q * phi (Y+b+ell q) (ell q)) - (Y^2/b-b)| ≤
      (8 * C * Y^2)/b^2 := by
  have hb' : b ≤ (Y+b)/2 := by linarith
  have hYb : 0 < Y+b := by linarith
  have h := band_wt_div_ell_error_sharp hM hb hb'
  have hid : (Y+b)^2*(1/b - 1/((Y+b)/2)) = Y^2/b-b := by
    field_simp
    ring
  have hweight : (∑ q ∈ band b ((Y+b)/2), wt q * phi (Y+b+ell q) (ell q)) =
      (Y+b)^2 * ∑ q ∈ band b ((Y+b)/2), wt q / ell q := by
    rw [mul_sum]; apply sum_congr rfl; intro q _
    simp only [phi, add_sub_cancel_right]; ring
  rw [hweight, ← hid, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (Y+b)^2 * (2*C/b^2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ ≤ (2*Y)^2 * (2*C/b^2) := mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ hYb.le (by linarith)).2 (by linarith)) (by positivity)
    _ = _ := by ring

/-- Uniform, absolute two-sided estimate. No upper cap on the ratio `Y/t`. -/
theorem pair_phi_error_aux {C t Y : ℝ} (hC : 0 ≤ C) (hM : MassError C) (ht : 1 ≤ t) (htY : t ≤ Y) :
    |pair Y t phi - phi Y t| ≤ (100*(C+1)^2)*Y^2/t^2 := by
  have ht0 : 0 < t := by linarith
  have hY := ht0.trans_le htY
  let s := band t Y
  let inner (b : ℝ) := ∑ q ∈ band b ((Y+b)/2), wt q * phi (Y+b+ell q) (ell q)
  let short := ∑ p ∈ s, wt p * (Y^2/ell p-ell p)
  have err1 : |pair Y t phi - short| ≤ (8*C*Y^2) * (10*(C+1)/t^2) := by
    change |(∑ p ∈ s, wt p * inner (ell p)) - ∑ p ∈ s, wt p * (Y^2/ell p-ell p)| ≤ _
    rw [← sum_sub_distrib]
    calc
      _ ≤ _ := abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ s, (8*C*Y^2) * (wt p / (ell p)^2) := by
        apply sum_le_sum; intro p hp
        obtain ⟨_, hb, hbY⟩ := mem_band.mp hp
        rw [← mul_sub, abs_mul, abs_of_nonneg (wt_nn _)]
        exact (mul_le_mul_of_nonneg_left (inner_error hC hM (ht0.trans hb) hbY) (wt_nn _)).trans_eq (by ring)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (band_wt_div_ell_sq_le hC hM ht htY) (by positivity)
  have err2 : |short - phi Y t| ≤ Y^2*(2*C/t^2)+2*C := by
    have hf : short = Y^2 * ∑ p ∈ s, wt p / ell p - ∑ p ∈ s, ell p * wt p := by
      rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro p _; ring
    have hid : Y^2*(1/t - 1/Y) - (Y-t) = phi Y t := by
      unfold phi; field_simp
    rw [hf, ← hid]
    calc
      _ = |Y^2*((∑ p ∈ s, wt p/ell p)-(1/t-1/Y)) - ((∑ p ∈ s, ell p*wt p)-(Y-t))| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact add_le_add (mul_le_mul_of_nonneg_left (band_wt_div_ell_error_sharp hM ht0 htY) (sq_nonneg _))
          (band_mass_error hM ht0.le htY)
  calc
    _ ≤ |pair Y t phi-short|+|short-phi Y t| := abs_sub_le ..
    _ ≤ _ := add_le_add err1 err2
    _ ≤ _ := by
      have ht2 : t^2 ≤ Y^2 := (sq_le_sq₀ ht0.le hY.le).mpr htY
      rw [le_div_iff₀ (sq_pos_of_pos ht0)]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left ht2 hC, mul_nonneg hC (sq_nonneg Y),
        mul_nonneg (sq_nonneg C) (sq_nonneg Y),sq_nonneg Y]

/-- Constants for first-Mertens comparison; their particular values are immaterial. -/
def errorConst (C : ℝ) : ℝ := 300 * (C+1)^2
def tiltConst (C : ℝ) : ℝ := 6720 * errorConst C
def threshold (C : ℝ) : ℝ := max (1 + 40*C) (1+4*(tiltConst C + errorConst C))

def tilted (C Y t : ℝ) : ℝ := phi Y t * (1 - tiltConst C / t)

theorem pair_phi_error {C t Y : ℝ} (hC : 0 ≤ C) (hM : MassError C) (ht : 1 ≤ t) (hY : 3*t ≤ Y) :
    |pair Y t phi - phi Y t| ≤ errorConst C * phi Y t / t := by
  have ht0 : 0 < t := by linarith
  refine (pair_phi_error_aux hC hM ht (by linarith)).trans ?_
  have hsq : Y^2 ≤ 3*(Y-t)^2 := by
    have hh := mul_nonneg (show 0 ≤ Y-3*t by linarith) (show 0 ≤ Y+t by linarith)
    nlinarith [sq_nonneg (Y-3*t), sq_nonneg t]
  unfold phi errorConst
  calc
    _ ≤ (100*(C+1)^2) * (3*(Y-t)^2)/t^2 := by gcongr
    _ = _ := by ring

theorem pair_linear (Y t a b : ℝ) (f g : ℝ → ℝ → ℝ) :
    pair Y t (fun V c => a*f V c + b*g V c) = a*pair Y t f + b*pair Y t g := by
  unfold pair
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro p _
  simp_rw [mul_add, sum_add_distrib, mul_add, ← mul_assoc]
  congr 1 <;> rw [Finset.mul_sum, Finset.mul_sum] <;> apply sum_congr rfl <;> intros <;> ring

theorem pair_mono {Y t : ℝ} {f g : ℝ → ℝ → ℝ}
    (h : ∀ p ∈ band t Y, ∀ q ∈ band (ell p) ((Y+ell p)/2),
      f (Y+ell p+ell q) (ell q) ≤ g (Y+ell p+ell q) (ell q)) :
    pair Y t f ≤ pair Y t g := by
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (sum_le_sum fun q hq =>
    mul_le_mul_of_nonneg_left (h p hp q hq) (wt_nn q)) (wt_nn p)

/-- The local subflow and the matching normalizer estimate, with absolute
    thresholds depending only on the first-Mertens error. -/
theorem tilted_pair_control {C t Y : ℝ} (hC : 0 ≤ C) (hM : MassError C)
    (ht : threshold C ≤ t) (hY : 3*t ≤ Y) :
    0 < tilted C Y t ∧ phi Y t/2 ≤ tilted C Y t ∧ tilted C Y t ≤ phi Y t ∧
      tilted C Y t ≤ pair Y t (tilted C) ∧ pair Y t (tilted C) ≤ 2 * tilted C Y t := by
  have h1 : 1+40*C ≤ t := (le_max_left ..).trans ht
  have h2 : 1+4*(tiltConst C+errorConst C) ≤ t := (le_max_right ..).trans ht
  have hD : 0 ≤ errorConst C := by unfold errorConst; positivity
  have hA : 0 ≤ tiltConst C := by unfold tiltConst; positivity
  have ht0 : 0 < t := by linarith only [h1,hC]
  have hP : 0 < phi Y t := div_pos (sq_pos_of_pos (by linarith)) ht0
  have ha0 := div_nonneg hA ht0.le
  have ha4 : tiltConst C / t ≤ 1/4 := (div_le_iff₀ ht0).2 (by linarith)
  have hd4 : errorConst C / t ≤ 1/4 := (div_le_iff₀ ht0).2 (by linarith)
  have hf : 0 ≤ 1-tiltConst C/t := by linarith
  have hf' : 1-tiltConst C/t ≤ 1 := by linarith
  have hlo : phi Y t * (3/4) ≤ tilted C Y t :=
    mul_le_mul_of_nonneg_left (by linarith only [ha4]) hP.le
  have hup : tilted C Y t ≤ phi Y t := mul_le_of_le_one_right hP.le hf'
  have hb := abs_le.mp (pair_phi_error hC hM (by linarith only [h1,hC]) hY)
  have hbudget : phi Y t - (errorConst C/t)*phi Y t ≤ pair Y t phi := by
    simp only [div_eq_mul_inv] at hb ⊢
    linarith only [hb.1]
  refine ⟨lt_of_lt_of_le (by positivity) hlo, (by linarith only [hlo,hP]), hup, ?_, ?_⟩
  · have hi : pair Y t (tilted C) =
        (1-tiltConst C/t) * pair Y t phi +
          tiltConst C * pair Y t (fun V c => phi V c * (1/t-1/c)) := by
      rw [← pair_linear]; apply congrArg (pair Y t); funext V c; unfold tilted; ring
    rw [hi]
    have hg := mul_le_mul_of_nonneg_left (pair_gain_lower hC hM h1 hY) hA
    have heq : tiltConst C * ((1/6720) * phi Y t/t) = (errorConst C/t)*phi Y t := by
      unfold tiltConst; ring
    rw [heq] at hg
    have hcost := mul_nonneg (div_nonneg hD ht0.le) hP.le
    have hsave := mul_le_of_le_one_left hcost hf'
    have hld := mul_le_mul_of_nonneg_left hbudget hf
    dsimp only [tilted]
    linarith only [hld,hg,hsave]
  · have hlt : pair Y t (tilted C) ≤ pair Y t phi := by
      apply pair_mono; intro p hp q hq
      have hc : 0 < ell q := lt_trans (lt_trans ht0 (mem_band.mp hp).2.1) (mem_band.mp hq).2.1
      exact mul_le_of_le_one_right (div_nonneg (sq_nonneg _) hc.le) (by linarith only [div_nonneg hA hc.le])
    have subcost := mul_le_mul_of_nonneg_right hd4 hP.le
    simp only [div_eq_mul_inv] at hb subcost hlo
    linarith only [hlt, hb.2, subcost,hlo,hP]

/-- More precise upper than two when the starting logarithm is large. -/
theorem tilted_pair_upper {C t Y : ℝ} (hC : 0 ≤ C) (hM : MassError C)
    (ht : threshold C ≤ t) (hY : 3*t ≤ Y) :
    pair Y t (tilted C) ≤ (1+(2*(errorConst C+tiltConst C))/t)*tilted C Y t := by
  have h1 : 1+40*C ≤ t := (le_max_left ..).trans ht
  have ht0 : 0 < t := by linarith only [h1,hC]
  have hD : 0 ≤ errorConst C := by unfold errorConst; positivity
  have hA : 0 ≤ tiltConst C := by unfold tiltConst; positivity
  have hlt : pair Y t (tilted C) ≤ pair Y t phi := by
    apply pair_mono; intro p hp q hq
    have hc : 0 < ell q := lt_trans (lt_trans ht0 (mem_band.mp hp).2.1) (mem_band.mp hq).2.1
    exact mul_le_of_le_one_right (div_nonneg (sq_nonneg _) hc.le) (by linarith only [div_nonneg hA hc.le])
  have hb := (abs_le.mp (pair_phi_error hC hM (by linarith only [h1,hC]) hY)).2
  have hhalf := (tilted_pair_control hC hM ht hY).2.1
  have hex : phi Y t = tilted C Y t + (tiltConst C/t)*phi Y t := by unfold tilted; ring
  have hpay := mul_le_mul_of_nonneg_left hhalf (div_nonneg (add_nonneg hD hA) ht0.le)
  simp only [div_eq_mul_inv] at hb hex hpay ⊢
  linarith only [hlt, hb, hex, hpay]

end
end Flow6
#print axioms Flow6.pair_phi_error
#print axioms Flow6.tilted_pair_control
#print axioms Flow6.tilted_pair_upper
