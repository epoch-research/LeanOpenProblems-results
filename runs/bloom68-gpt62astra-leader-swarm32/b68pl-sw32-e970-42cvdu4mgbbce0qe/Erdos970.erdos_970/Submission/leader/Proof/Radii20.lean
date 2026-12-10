import Submission.Proof.Face20

/-! Fiscal bounds for a logarithmic enlargement of the square-root Selberg radius. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Host20
open Filter Real
noncomputable section

def safe (Y : ℝ) : ℕ := ⌊√Y⌋₊
def upper (Y b : ℝ) : ℕ := ⌊√Y * (log Y)^b⌋₊
def cut (Y b : ℝ) : ℕ := ⌊√Y / (log Y)^(b+2)⌋₊
def price (Y C : ℝ) := log Y/2 + C*log (log Y)

/-- The near-large pair threshold is `√Y/log^(b+2) Y`; both the discarded
rectangle error and the product ratio used when opening the remaining cofactors
are controlled. -/
structure Radii (Y b : ℝ) : Prop where
  cut_pos : 0 < cut Y b
  cut_safe : cut Y b ≤ safe Y
  safe_upper : safe Y ≤ upper Y b
  safe_sq : (safe Y : ℝ)^2 ≤ Y
  raw_price : (upper Y b:ℝ)*cut Y b*(1+log ((upper Y b:ℝ)/cut Y b)) ≤ Y
  ratio : (upper Y b:ℝ)/cut Y b ≤ (log Y)^(2*b+3)
  safe_log : log Y/2 ≤ log (safe Y+1:ℝ)

private lemma logpow_le {b a c : ℝ} (ha : 0<a) (hc : 0<c) :
    ∀ᶠ Y : ℝ in atTop, (log Y)^b ≤ c*Y^a := by
  filter_upwards [eventually_gt_atTop (1:ℝ), (isLittleO_log_rpow_rpow_atTop (s:=a) b ha).bound hc] with Y hY h
  simpa only [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (log_nonneg hY.le) _),
    abs_of_nonneg (rpow_nonneg (by linarith : 0≤Y) _)] using h

theorem radii_eventually (b : ℝ) (hb : 0≤b) : ∀ᶠ Y : ℝ in atTop, Radii Y b := by
  filter_upwards [eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop 2,
    logpow_le (b:=b+2) (a:=1/2) (by norm_num) (by norm_num : (0:ℝ)<1/2)] with Y hY hL hsmall
  have hy : 0 < Y := by positivity
  have hl : 0 < log Y := by linarith
  have hl1 : 1≤log Y := by linarith
  let V := upper Y b; let X := cut Y b
  have h1 : 1≤(log Y)^(b+2) := one_le_rpow hl1 (by linarith)
  have hb1 : 1≤(log Y)^b := one_le_rpow hl1 hb
  have hden := rpow_pos_of_pos hl (b+2)
  have hx' : 2≤√Y/(log Y)^(b+2) := by
    rw [le_div_iff₀ hden, sqrt_eq_rpow]; linarith
  have hx : 1≤X := Nat.le_floor (by simpa using (by linarith : 1≤√Y/(log Y)^(b+2)))
  have hx1 : 1≤(X:ℝ) := by exact_mod_cast hx
  have hXb : X ≤ safe Y := Nat.floor_le_floor (div_le_self (sqrt_nonneg _) h1)
  have hBV : safe Y≤V := Nat.floor_le_floor <| le_mul_of_one_le_right (sqrt_nonneg _) hb1
  have vx : 0 < (V:ℝ) := by exact_mod_cast (hx.trans (hXb.trans hBV) : 0<V)
  have xx : 0 < (X:ℝ) := by positivity
  have vbound : (V:ℝ) ≤ √Y * (log Y)^b := Nat.floor_le (by positivity)
  have xbound : (X:ℝ) ≤ √Y / (log Y)^(b+2) := Nat.floor_le (by positivity)
  have xb2 : √Y ≤ 2*X * (log Y)^(b+2) := by
    apply (div_le_iff₀ hden).mp
    have u : √Y/(log Y)^(b+2) < (X:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have base2 : (safe Y:ℝ)^2 ≤ Y := by
    exact (pow_le_pow_left₀ (by positivity) (Nat.floor_le (sqrt_nonneg _)) 2).trans_eq (sq_sqrt hy.le)
  have bound : (V:ℝ)*X ≤ Y/(log Y)^2 := calc
    _ ≤ (√Y*(log Y)^b) * (√Y/(log Y)^(b+2)) := mul_le_mul vbound xbound X.cast_nonneg (by positivity)
    _ = _ := by
      rw [rpow_add hl, rpow_two]
      field_simp [(rpow_pos_of_pos hl b).ne', hl.ne']
      nlinarith only [sq_sqrt hy.le, mul_self_nonneg (log Y)]
  have vY : (V:ℝ) ≤ Y := (le_mul_of_one_le_right vx.le hx1).trans (bound.trans <| div_le_self hy.le (by nlinarith))
  have hlog : log ((V:ℝ)/X) ≤ log Y := log_le_log (div_pos vx xx) ((div_le_self vx.le hx1).trans vY)
  refine ⟨hx, hXb,hBV,base2,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (by nlinarith [hlog, sq_nonneg (log Y-1)] : 1+log ((V:ℝ)/X) ≤ (log Y)^2) (by positivity)).trans <| (le_div_iff₀ (by positivity)).mp bound
  · apply (div_le_iff₀ xx).mpr
    calc
      _ ≤ √Y * (log Y)^b := vbound
      _ ≤ (2*X*(log Y)^(b+2))*(log Y)^b := mul_le_mul_of_nonneg_right xb2 (by positivity)
      _ = 2 * (log Y)^(2*b+2) * X := by rw [show 2*b+2 = (b+2)+b by ring, rpow_add hl (b+2) b]; ring
      _ ≤ log Y * (log Y)^(2*b+2) * X := by gcongr
      _ = _ := by rw [show 2*b+3 = (2*b+2)+1 by ring, rpow_add_one hl.ne']; ring
  · rw [show log Y/2 = log (√Y) by rw [log_sqrt hy.le]]
    exact log_le_log (sqrt_pos.mpr hy) (Nat.lt_floor_add_one _).le

/-- Every high arm lies above any fixed power smaller than the square root. -/
theorem cut_lower (b a : ℝ) (ha : 0≤a) (ha' : a<1/2) :
    ∀ᶠ Y : ℝ in atTop, Y^a ≤ (cut Y b:ℝ) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),logpow_le (b:=b+2) (a:=1/2-a) (by linarith) (by norm_num : (0:ℝ)<1/2)] with Y hY h
  have hy : 0<Y := zero_lt_one.trans hY
  have hb := rpow_pos_of_pos (log_pos hY) (b+2)
  have h1 := one_le_rpow hY.le ha
  have h2 : 2*Y^a ≤ √Y/(log Y)^(b+2) := by
    rw [le_div_iff₀ hb, sqrt_eq_rpow]
    have eqn : Y^a *Y^(1/2-a) = Y^(1/2:ℝ) := by rw [←rpow_add hy]; ring_nf
    nlinarith only [eqn,mul_le_mul_of_nonneg_left h (rpow_nonneg hy.le a)]
  have hf : √Y/(log Y)^(b+2) < (cut Y b:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

lemma price_eventually (C K : ℝ) (hC : 0≤C) (hK : 0≤K) :
    ∀ᶠ Y : ℝ in atTop, 0<price Y C ∧ price Y C*(price Y C+K+log (log Y)+1) ≤ Y := by
  let z := (C+1)*(C+K+3)
  have hz : 0<z := by positivity
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 2, logpow_le (b:=2) (a:=1) (by norm_num) (inv_pos.mpr hz)] with Y hL hlim
  rw [rpow_one,rpow_two] at hlim
  have h1 : 1≤log Y := by linarith
  have h2 := log_le_sub_one_of_pos (x:=log Y) (by linarith)
  have T : 0<price Y C := by unfold price; positivity [log_nonneg h1]
  have t1 : price Y C≤(C+1)*log Y := by dsimp [price]; nlinarith [mul_le_mul_of_nonneg_left h2 hC]
  have t2 : price Y C+K+log (log Y)+1≤(C+K+3)*log Y := by nlinarith [mul_le_mul_of_nonneg_left h1 hK]
  refine ⟨T,?_⟩
  calc
    _ ≤ ((C+1)*log Y)*((C+K+3)*log Y) := mul_le_mul t1 t2 (by positivity [log_nonneg h1]) (by positivity)
    _ = z*(log Y)^2 := by ring
    _ ≤ Y := by simpa only [←mul_assoc,mul_inv_cancel₀ hz.ne',one_mul] using mul_le_mul_of_nonneg_left hlim hz.le

end
end Erdos970.Host20
