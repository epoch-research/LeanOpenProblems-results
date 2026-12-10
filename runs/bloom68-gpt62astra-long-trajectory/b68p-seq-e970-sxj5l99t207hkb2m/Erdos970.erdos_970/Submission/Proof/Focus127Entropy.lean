import Submission.Proof.Focus127Sizes
import Submission.Proof.LinePack125

/-! # Size of the actual record/line pigeonhole and its effect on density -/
namespace Erdos970.Research.Focus127
open Finset LinePack125 Packet126 Real Filter
open scoped Topology
noncomputable section

/-- Scheduled parameters, including the grid ceiling and the rational floor
in `lineBudget`. This is a `sqrt L log L` bound, not merely `o(log P)`. -/
theorem catalogue_price (r : ℕ) {b M E : ℝ} (hb : 0≤b) (hM : 0≤M) (hE : 0≤E) :
    ∃ D > (0:ℝ), ∀ᶠ L : ℝ in atTop,
      let k := ⌊sqrt L⌋₊; let G := ⌈L^(2*b+20)⌉₊; let V := ⌊L^E⌋₊; let S := ⌊L^(M/8)⌋₊
      ∀ τ : ℚ, L^(-b) ≤ (τ:ℝ) →
        ((catalogue r k G V).card*lineBudget S τ : ℕ) ≤ exp (D*scaleLoss L) := by
  let d := 2*b+21; let f := M/8+b+2
  let D := d+2*r*E+2*f
  have dp : 0<d := by dsimp [d]; linarith
  have fp : 0<f := by dsimp [f]; linarith
  have Dr : 0<D := by dsimp [D]; positivity
  refine ⟨D,Dr,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with L hl
  dsimp only; intro τ thr
  have hl1 : 1≤L := by linarith
  have lp := zero_lt_one.trans_le hl1
  have dt := rpow_pos_of_pos lp (-b); have tp := dt.trans_le thr
  have tq : 0<τ := by exact_mod_cast tp
  let k := ⌊sqrt L⌋₊; let G := ⌈L^(2*b+20)⌉₊; let V := ⌊L^E⌋₊; let S := ⌊L^(M/8)⌋₊
  have hs := one_le_sqrt.mpr hl1; have lg := log_nonneg hl1
  have hG : 0<G := Nat.ceil_pos.mpr (rpow_pos_of_pos lp _)
  have hV : 0<V := (Nat.one_le_floor_iff _).mpr (one_le_rpow hl1 hE)
  have v : (V:ℝ) ≤ L^E := Nat.floor_le (rpow_nonneg lp.le _)
  have s : (S:ℝ) ≤ L^(M/8) := Nat.floor_le (rpow_nonneg lp.le _)
  have k' : (k:ℝ) ≤ sqrt L := Nat.floor_le (sqrt_nonneg _)
  have g : (G:ℝ) ≤ L^d := calc
    _ ≤ L^(2*b+20)+1 := (Nat.ceil_lt_add_one (rpow_nonneg lp.le _)).le
    _ ≤ L^(2*b+20)*L := by nlinarith only [one_le_rpow hl1 (show 0≤2*b+20 by linarith),
                              mul_le_mul_of_nonneg_left hl (rpow_nonneg lp.le (2*b+20))]
    _ = _ := by rw [← rpow_add_one lp.ne']; dsimp [d]; congr 1; ring
  have vLog := (log_le_log (Nat.cast_pos.mpr hV) v).trans_eq (log_rpow lp E)
  have gLog := (log_le_log (Nat.cast_pos.mpr hG) g).trans_eq (log_rpow lp d)
  let cat := catalogue r k G V
  have price : (cat.card:ℝ) ≤ exp ((d+2*r*E)*scaleLoss L) := by
    by_cases h : cat.card=0
    · simp [h,(exp_pos _).le]
    rw [←log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]
    have e := (catalogue_log r k G V hG hV).trans (add_le_add gLog
        (mul_le_mul (mul_le_mul_of_nonneg_left k' (by positivity)) vLog (log_natCast_nonneg _) (by positivity)))
    apply e.trans; unfold scaleLoss
    nlinarith only [le_mul_of_one_le_left (mul_nonneg dp.le lg) hs]
  have floor : ((⌊4*(S:ℚ)/τ⌋₊:ℕ):ℝ) ≤ 4*(S:ℝ)/(τ:ℝ) := by
    exact_mod_cast Nat.floor_le (by positivity : 0≤4*(S:ℚ)/τ)
  have bnd : (lineBudget S τ:ℝ) ≤ exp (2*f*scaleLoss L) := by
    have ab : 4*(S:ℝ)/τ ≤ L^f := calc
      _ ≤ 4*L^(M/8)/L^(-b) := div_le_div₀ (by positivity) (by gcongr) dt thr
      _ = 4*L^(M/8+b) := by rw [rpow_neg lp.le,div_inv_eq_mul,mul_assoc,←rpow_add lp]
      _ ≤ L^(M/8+b)*L^2 := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right (show (4:ℝ)≤L^2 by nlinarith) (rpow_nonneg lp.le (M/8+b))
      _ = _ := by dsimp [f]; rw [rpow_add lp (M/8+b) 2]; norm_num
    change (((⌊4*(S:ℚ)/τ⌋₊^2:ℕ):ℝ)) ≤ _; rw [Nat.cast_pow]
    calc _ ≤ (L^f)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (floor.trans ab) _
         _ = exp (2*(f*log L)) := by rw [← exp_log (pow_pos (rpow_pos_of_pos lp f) 2),log_pow,log_rpow lp]; norm_num
         _ ≤ _ := exp_le_exp.mpr (by unfold scaleLoss; nlinarith only [le_mul_of_one_le_left (mul_nonneg fp.le lg) hs])
  rw [Nat.cast_mul]; apply (mul_le_mul price bnd (Nat.cast_nonneg _) (exp_pos _).le).trans_eq
  rw [←exp_add]; dsimp only [D]; congr 1; ring

/-- Quantitative pigeonhole with a sparse initial cohort. -/
theorem thin_out {P O I K : ℕ} {b c D L : ℝ} (hl : 1≤L) (hb : 0≤b)
    (dense : (P:ℝ)*exp (-c*scaleLoss L) ≤ O) (selected : L^(-b)*O ≤ (I:ℝ))
    (price : (K:ℝ) ≤ exp (D*scaleLoss L)) :
    (K:ℝ)*(P*exp (-(c+b+D)*scaleLoss L)) ≤ I := by
  have lp := zero_lt_one.trans_le hl
  have lg := log_nonneg hl
  have loss : log L ≤ scaleLoss L := le_mul_of_one_le_left lg (one_le_sqrt.mpr hl)
  have frac : exp (-b*scaleLoss L) ≤ L^(-b) := by
    rw [←log_le_log_iff (exp_pos _) (rpow_pos_of_pos lp _),log_exp,log_rpow lp]
    linarith only [mul_le_mul_of_nonneg_left loss hb]
  calc _ ≤ exp (D*scaleLoss L)*(P*exp (-(c+b+D)*scaleLoss L)) := by gcongr
       _ = exp (-b*scaleLoss L)*((P:ℝ)*exp (-c*scaleLoss L)) := by
         rw [mul_left_comm _ (P:ℝ),mul_left_comm _ (P:ℝ),←exp_add,←exp_add]; congr 2; ring
       _ ≤ L^(-b)*O := mul_le_mul frac dense (by positivity) (rpow_nonneg lp.le _)
       _ ≤ _ := selected

end
end Erdos970.Research.Focus127
