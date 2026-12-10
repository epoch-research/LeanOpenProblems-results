import Submission.Proof.CostMask2
import Submission.Proof.TicketCat15

/-! Imposing an actual primorial/signature product budget on a cost-binned detection event. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.PeriodGate2
open Finset Filter Real CostMask
open scoped Classical
noncomputable section

def modulus (w : ℝ) (S : Finset ℕ) : ℕ := primorial ⌊w⌋₊ * ∏ p∈S,p

private lemma log_small {η : ℝ} (hη : 0<η) : ∀ᶠ w : ℝ in atTop,
    w^(1-η)*(2*log w) ≤ w/2 := by
  have h := (isLittleO_log_rpow_atTop hη).bound (by norm_num : 0<(1/4:ℝ))
  filter_upwards [h,eventually_gt_atTop 1] with w hl hw
  have hw0 : 0<w := zero_lt_one.trans hw
  simp only [Real.norm_of_nonneg (log_nonneg hw.le),Real.norm_of_nonneg (rpow_nonneg hw0.le _)] at hl
  calc _ ≤ w^(1-η)*(2*((1/4)*w^η)) := by gcongr
       _ = (w^(1-η)*w^η)/2 := by ring
       _ = _ := by rw [←rpow_add hw0,sub_add_cancel,rpow_one]

private lemma tail_small (A : ℝ) : ∀ᶠ w : ℝ in atTop, 2*exp (-(w/2)/(4*(2*log w))) ≤ w^(-A) := by
  have hc : 0 < 1/(16*(|A|+2)) := by positivity
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num:0<(1:ℝ))).bound hc
  filter_upwards [h,tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop 1] with w hL hl hw
  have hw0 := zero_lt_one.trans hw
  have hl0 : 0<log w := by linarith only [hl]
  simp only [rpow_one,rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hw0.le] at hL
  have hcost : (log w)^2*(16*(|A|+2)) ≤ w := by
    apply (le_div_iff₀ (by positivity : 0<16*(|A|+2))).mp
    simpa only [one_div,inv_mul_eq_div] using hL
  apply (log_le_log_iff (by positivity) (rpow_pos_of_pos hw0 _)).mp
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp,log_rpow hw0]
  have hclaim : log 2 + A*log w ≤ w/(16*log w) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc (log 2+A*log w)*(16*log w) ≤ (log w+|A| * log w)*(16*log w) := by
               have h₂ := (log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))).trans (show 2-1≤log w by linarith only [hl])
               exact mul_le_mul_of_nonneg_right (add_le_add h₂ (mul_le_mul_of_nonneg_right (le_abs_self _) hl0.le)) (by positivity)
         _ ≤ (log w)^2*(16*(|A|+2)) := by nlinarith only [sq_nonneg (log w)]
         _ ≤ _ := hcost
  have he : -(w/2)/(4*(2*log w)) = -(w/(16*log w)) := by ring
  linarith only [hclaim,he]

lemma core_price (w : ℝ) (hw : 0≤w) : log (primorial ⌊w⌋₊) ≤ 3*w := by
  have hp := primorial_le_four_pow ⌊w⌋₊
  have hp' : (primorial ⌊w⌋₊:ℝ) ≤ (4:ℝ)^⌊w⌋₊ := by exact_mod_cast hp
  have h := log_le_log (Nat.cast_pos.2 (primorial_pos _)) hp'
  rw [log_pow] at h
  calc _ ≤ (⌊w⌋₊:ℝ)*log 4 := h
       _ ≤ w*3 := by gcongr; exact Nat.floor_le hw; exact (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
       _ = _ := mul_comm _ _

lemma modulus_price (w : ℝ) (hw : 0≤w) (S : Finset ℕ) (hs : ∀p∈S,0<p)
    (h : ∑p∈S,log p ≤ w) : (modulus w S:ℝ) ≤ exp (4*w) := by
  have hprod : (0:ℝ)<∏p∈S,(p:ℝ) := prod_pos fun p hp ↦ Nat.cast_pos.mpr (hs p hp)
  change ((primorial ⌊w⌋₊ * ∏p∈S,p:ℕ):ℝ) ≤ _
  rw [Nat.cast_mul,Nat.cast_prod,←log_le_iff_le_exp (mul_pos (Nat.cast_pos.mpr (primorial_pos _)) hprod),
    log_mul (Nat.cast_ne_zero.mpr (primorial_ne_zero _)) hprod.ne',log_prod (fun p hp ↦ (Nat.cast_pos.mpr (hs p hp)).ne')]
  linarith only [core_price w hw,h]

/-- For all powers, little failure probability for imposing the *actual* period.
Any other signature or row requirements can be part of `E`. The total expected
cardinality may be given with any fixed exponent saving `η>0`; e.g. `.001`. -/
theorem trim {η : ℝ} (hη : 0<η) (A : ℝ) : ∀ᶠ w : ℝ in atTop,
    ∀ (P : Finset ℕ) (h : ℕ→ℝ), (∀p∈P, 0<p ∧ (p:ℝ) ≤ w^2) →
    (∀p∈P, 0 ≤ h p) → (∀p∈P, h p ≤ 1) → (∑p∈P,h p) ≤ w^(1-η) →
    ∀ E : Finset ℕ→Prop, pr P h E - w^(-A) ≤
      pr P h (fun S ↦ E S ∧ (modulus w S:ℝ) ≤ exp (4*w)) := by
  filter_upwards [tail_small A,log_small hη,eventually_gt_atTop 1] with w hTail hs hw
  have hw0 : 0<w := zero_lt_one.trans hw
  have hl : 0<log w := log_pos hw
  intro P h hP h0 h1 hM E
  let Z := ∑ p∈P,h p*log p
  have hcap (p) (hp:p∈P) : log p ≤ 2*log w := by
    have h' := log_le_log (Nat.cast_pos.2 (hP p hp).1) (hP p hp).2
    simpa only [log_pow,Nat.cast_ofNat] using h'
  have hZ : Z≤w/2 := by
    calc _ ≤ ∑p∈P,h p*(2*log w) := sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hcap p hp) (h0 p hp)
         _ = (∑p∈P,h p)*(2*log w) := (sum_mul ..).symm
         _ ≤ _ := (mul_le_mul_of_nonneg_right hM (by positivity)).trans hs
  let bad (S : Finset ℕ) := w/2 ≤ |(∑p∈S,log p)-Z|
  have hBad : pr P h bad ≤ w^(-A) := by
    have h' := affordable_cost P h (fun p ↦ log p) h0 h1 (M:=w/2) (ε:=1) (by norm_num) (by norm_num)
      (by positivity : 0<2*log w) (fun p _ ↦ log_natCast_nonneg p) hcap hZ
    exact (by simpa only [one_mul,one_pow,neg_one_mul,bad,Z] using h' : pr P h bad ≤ 2*exp (-(w/2)/(4*(2*log w)))).trans hTail
  let good (S:Finset ℕ) := E S ∧ ¬bad S
  have hg : pr P h E ≤ pr P h good + pr P h bad := by simpa [good] using
    (gate P h h0 h1 E ({()}:Finset Unit) (fun _ ↦ bad))
  have hmono : pr P h good ≤ pr P h (fun S ↦ E S ∧ (modulus w S:ℝ)≤exp (4*w)) := by
    apply avg_mono P h h0 h1; intro S hS
    by_cases hg' : good S
    · have hn : |(∑p∈S,log p)-Z| < w/2 := lt_of_not_ge hg'.2
      have hbound := modulus_price w hw0.le S (fun p hp ↦ (hP p (hS hp)).1) (by linarith only [le_abs_self ((∑p∈S,log p)-Z),hn,hZ])
      simp [hg',hg'.1,hbound]
    · simp only [hg',if_false]; split_ifs <;> norm_num
  linarith only [hg,hBad,hmono]

end
end Erdos970.PeriodGate2
