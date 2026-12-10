import FormalConjecturesUtil
import Submission.Proof.TinyKeys5

/-! # Sizes of a true natural pivot and its parent graph

The natural dyadic arm is large on the ambient scale `Y`, even if the sieve
witness used the integer radius `Y.sqrt`. The graph-box upper bound does not
need every potential parent vertex to be a genuine surviving stride. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.PivotClock13
open Filter Real

/-- Fiscal-polynomial notation used in the file is equivalent to the real
small-power convention. Only the implication used by the receipt is needed. -/
theorem real_price {v : ℕ → ℕ} (hs : ∀ n : ℕ, ∀ᶠ Y : ℕ in atTop, (v Y)^n ≤ Y)
    {t : ℝ} (ht : 0<t) : ∀ᶠ Y : ℕ in atTop, (v Y:ℝ) ≤ (Y:ℝ)^t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t⁻¹)
  have hn' : 0<(n:ℝ) := (inv_pos.mpr ht).trans hn
  have hrate : (n:ℝ)⁻¹ ≤ t := by
    exact (inv_le_comm₀ hn' ht).mpr hn.le
  filter_upwards [hs n,eventually_ge_atTop 1] with Y hy hY
  have h := (le_rpow_inv_iff_of_pos (by positivity : 0≤(v Y:ℝ)) (by positivity : 0≤(Y:ℝ)) hn').mpr
    (by rw [rpow_natCast]; exact_mod_cast hy)
  exact h.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast hY) hrate)

theorem multiplier {v : ℕ → ℕ} (hs : ∀ n : ℕ, ∀ᶠ Y : ℕ in atTop, (v Y)^n ≤ Y)
    (T : ℕ) {t : ℝ} (ht : 0<t) : ∀ᶠ Y : ℕ in atTop, 4*(((2*v Y)^T:ℕ):ℝ) ≤ (Y:ℝ)^t := by
  let r := t/(2*((T:ℝ)+1))
  have hr : 0<r := by dsimp only [r]; positivity
  have hx : r*((T:ℝ)+1)=t/2 := by dsimp [r]; field_simp
  have hp : r*T ≤ t/2 := by nlinarith
  have hhalf : 0<t/2 := by linarith
  filter_upwards [real_price hs hr,eventually_ge_atTop 1,
    (tendsto_rpow_atTop hhalf |>.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4*(2:ℝ)^T)] with Y hv hY hc
  have hY' : 1≤(Y:ℝ) := by exact_mod_cast hY
  change 4*(2:ℝ)^T ≤ (Y:ℝ)^(t/2) at hc
  have hp' : (v Y:ℝ)^T ≤ (Y:ℝ)^(t/2) := calc
    _ ≤ ((Y:ℝ)^r)^T := by gcongr
    _ = (Y:ℝ)^(r*(T:ℝ)) := (rpow_mul_natCast (Nat.cast_nonneg _) _ _).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_le hY' hp
  push_cast
  rw [mul_pow,←mul_assoc]
  calc
    _ ≤ (Y:ℝ)^(t/2) * (Y:ℝ)^(t/2) := mul_le_mul hc hp' (by positivity) (by positivity)
    _ = _ := by rw [←rpow_add (by linarith : 0<(Y:ℝ))]; congr 1; ring

/-- `B` pays the actual pivot scale `(2*w)^T`. Proof works for any
radius cut with the displayed inequalities, without using limits of logs. -/
theorem pivot {Y B A D g : ℕ} {k t : ℝ} (hY : 4≤Y)
    (hlo : Y.sqrt ≤ 2*B*min A D) (hA : A≤Y.sqrt) (hD : D≤Y.sqrt)
    (hg : g≤B) (hsmall : 4*(B:ℝ) ≤ (Y:ℝ)^(1/2-k)) (hgra : 4*(B:ℝ) ≤ (Y:ℝ)^t) :
    (Y:ℝ)^k ≤ A ∧ (Y:ℝ)^k ≤ D ∧ ((4*g*A*D:ℕ):ℝ) ≤ (Y:ℝ)^(1+t) := by
  have hy : (0:ℝ)<Y := by exact_mod_cast (by omega : 0<Y)
  have hR : 1 ≤ Y.sqrt := Nat.le_sqrt.mpr (by omega)
  have hroot : sqrt (Y:ℝ) ≤ 2*(Y.sqrt:ℝ) := by
    have h := real_sqrt_le_nat_sqrt_succ (a:=Y)
    have hh : (1:ℝ)≤Y.sqrt := by exact_mod_cast hR
    linarith
  have hm : (Y.sqrt:ℝ)≤2*(B:ℝ)*(min A D:ℕ) := by exact_mod_cast hlo
  have hprod : (Y:ℝ)^(1/2-k)*(Y:ℝ)^k = sqrt (Y:ℝ) := by
    rw [←rpow_add hy,sub_add_cancel,←sqrt_eq_rpow]
  have hlow : (Y:ℝ)^k ≤ (min A D:ℕ) := by
    apply (le_of_mul_le_mul_left (a:=(Y:ℝ)^(1/2-k)) _ (rpow_pos_of_pos hy _))
    rw [hprod]
    nlinarith [mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α:=ℝ) (min A D))]
  refine ⟨hlow.trans (by exact_mod_cast min_le_left A D),hlow.trans (by exact_mod_cast min_le_right A D),?_⟩
  have har : (A:ℝ)*D ≤ Y := by exact_mod_cast (Nat.mul_le_mul hA hD).trans (Nat.sqrt_le Y)
  have hg' : 4*(g:ℝ) ≤ (Y:ℝ)^t := (by gcongr : 4*(g:ℝ) ≤ 4*(B:ℝ)).trans hgra
  rw [rpow_add hy,rpow_one,mul_comm (Y:ℝ)]
  push_cast
  nlinarith [mul_le_mul hg' har (by positivity) (rpow_nonneg hy.le _)]

/-- Genuine ambient fiscal bound for the initial pivot rectangle. Optional
`E Y` represents *any* fixed-stage subpower expense such as `W^384 Q`.
The result is simultaneous over all rectangle and row choices. -/
lemma eventually_geometry {w E : ℕ→ℕ} (hs : ∀ n : ℕ, ∀ᶠ Y : ℕ in atTop, (w Y)^n ≤ Y)
    (hc : ∀ n : ℕ, ∀ᶠ Y : ℕ in atTop, (E Y)^n ≤ Y) (T : ℕ) {k t : ℝ}
    (hk : 0<k) (hk' : k<1/2) (ht : 0<t) :
    ∀ᶠ Y : ℕ in atTop, ∀ A D g : ℕ, Y.sqrt ≤ 2*(2*w Y)^T*min A D →
      A≤Y.sqrt → D≤Y.sqrt → g≤(2*w Y)^T → (Y:ℝ)^k ≤ A ∧ (Y:ℝ)^k ≤ D ∧
      E Y ≤ min A D ∧ ((4*g*A*D:ℕ):ℝ) ≤ (Y:ℝ)^(1+t) := by
  filter_upwards [multiplier hs T (sub_pos.mpr hk'),multiplier hs T ht,real_price hc hk,eventually_ge_atTop 4] with Y hL hU hE hY
  intro A D g h hA hD hg
  obtain ⟨ha,hd,hN⟩ := pivot hY h hA hD hg hL hU
  exact ⟨ha,hd,le_min (by exact_mod_cast hE.trans ha) (by exact_mod_cast hE.trans hd),hN⟩

end Erdos970.PivotClock13
