import Submission.Proof.Group127

/-! # Uniform numerical prices in one (possibly sparse) dyad

The price estimates are uniform for every abscissa moment order at most `L`.
The actual order, chosen in `Focus127Order`, is an integer logarithm. No PNT is used. -/
namespace Erdos970.Research.Focus127
open Finset LinePack125 Packet126 Real Filter
open scoped Topology
noncomputable section

def scaleLoss (L : ℝ) := sqrt L * log L

/-- The little-o comparison needed even for arbitrarily large fixed losses. -/
theorem loss_small {ε : ℝ} (ep : 0<ε) : ∀ᶠ L : ℝ in atTop, scaleLoss L ≤ ε*L := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).bound ep
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with L h hl
  have hh : log L ≤ ε*sqrt L := by simpa only [←sqrt_eq_rpow,Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_of_nonneg (log_nonneg hl)] using h
  unfold scaleLoss; calc _ ≤ sqrt L*(ε*sqrt L) := mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)
                         _ = _ := by nlinarith [sq_sqrt (zero_le_one.trans hl)]

/-- A strict log-power margin absorbs any fixed multiplicative constant. -/
theorem power_margin {a b : ℝ} (gap : a<b) (c : ℝ) : ∀ᶠ L : ℝ in atTop, c*L^a < L^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr gap)).eventually_gt_atTop c,eventually_gt_atTop (0:ℝ)] with L h hl
  calc _ < L^(b-a)*L^a := mul_lt_mul_of_pos_right h (rpow_pos_of_pos hl _)
       _ = _ := by rw [←rpow_add hl,sub_add_cancel]

/-- Uniform crude receipt count. Bounding `log P` suffices, because all
bank bases eventually have `log Y ≥ 1`. -/
theorem receipts_le {P Y : ℕ} {L : ℝ} (p0 : 0<P) (pl : log P ≤ L) (hl : 1≤L) (yb : 1≤log Y) :
    (Nat.log Y P:ℝ) ≤ L ∧ (Nat.log Y (4*P^2):ℝ) ≤ 4*L := by
  have h (n : ℕ) : (Nat.log Y n:ℝ) ≤ log n := (natLog_le_logb n Y).trans (div_le_self (log_natCast_nonneg _) yb)
  refine ⟨(h P).trans pl,(h _).trans ?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by norm_num) (by positivity),log_pow]
  have := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num at *; linarith

/-- All target losses (including true matches counted at the hypothetical
`sqrt Y` threshold) and the strict triple-packing gap. Only `δY ≤ n`.
The moment order may be as large as `L` in these two tests. -/
theorem dyad_prices {b M : ℝ} (hb : 0≤b) (gap : 8*b+8<M) : ∀ᶠ L : ℝ in atTop,
    let δ := L^(-b); let S := ⌊L^(M/8)⌋₊
    ∀ P Y n j : ℕ, 0<P → log P ≤ L → L^M ≤ (Y:ℝ) → δ*Y ≤ n → (j:ℝ) ≤ L →
      1<Y ∧ 0<S ∧ sqrt Y + Nat.log Y P + j ≤ (δ/2)*n ∧
        8*(S:ℝ)^2*(Nat.log Y (4*P^2):ℝ) < δ^3*n ∧
        (S:ℝ)/((δ/2)*Y) ≤ L^(-(M/2)) := by
  have mp : 0<M := by linarith
  filter_upwards [power_margin (show 2*b<M/2 by linarith) 4,power_margin (show 1+2*b<M by linarith) 8,
    power_margin (show 1+M/4+4*b<M by linarith) 32,power_margin (show M/8+b+M/2<M by linarith) 2,
    (tendsto_rpow_atTop mp).eventually_ge_atTop (exp 2),eventually_ge_atTop (1:ℝ)] with L hroot hlin hgap hratio hbig hl
  dsimp only; intro P Y n j pp pl yl density jl
  let δ := L^(-b); let S := ⌊L^(M/8)⌋₊
  have lp := zero_lt_one.trans_le hl; have dt : 0<δ := rpow_pos_of_pos lp _
  have yp : (0:ℝ)<Y := (rpow_pos_of_pos lp _).trans_le yl
  have lg : 2≤log Y := by simpa using log_le_log (exp_pos _) (hbig.trans yl)
  have yb : 1<Y := Nat.one_lt_cast.mp ((log_pos_iff yp.le).mp (by linarith))
  obtain ⟨rp,rd⟩ := receipts_le pp pl hl (by linarith : 1 ≤ log Y)
  have sp : 0<S := (Nat.one_le_floor_iff _).mpr (one_le_rpow hl (by linarith : 0≤M/8))
  have su : (S:ℝ)≤L^(M/8) := Nat.floor_le (rpow_nonneg lp.le _)
  have ds (k : ℕ) : δ^k=L^(-b*k) := by rw [← rpow_natCast δ k]; exact (rpow_mul lp.le _ _).symm
  have root : 4*sqrt Y ≤ δ^2*Y := by
    have h : 4 ≤ δ^2*sqrt Y := calc
      (4:ℝ) = (4*L^(2*b))*δ^2 := by rw [ds, mul_assoc, ← rpow_add lp]; norm_num; ring_nf; simp
      _ ≤ L^(M/2)*δ^2 := mul_le_mul_of_nonneg_right hroot.le (sq_nonneg _)
      _ ≤ sqrt Y * δ^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [sqrt_eq_rpow,show M/2=M*(1/2) by ring,rpow_mul lp.le]; exact rpow_le_rpow (rpow_nonneg lp.le _) yl (by norm_num)
      _ = _ := mul_comm ..
    calc _ ≤ (δ^2*sqrt Y)*sqrt Y := mul_le_mul_of_nonneg_right h (sqrt_nonneg _)
         _ = _ := by rw [mul_assoc,Real.mul_self_sqrt yp.le]
  have lin : 8*L ≤ δ^2*Y := calc
    _ = (8*L^(1+2*b))*δ^2 := by rw [ds,mul_assoc,←rpow_add lp]; norm_num; ring_nf; simp
    _ ≤ Y*δ^2 := mul_le_mul_of_nonneg_right (hlin.le.trans yl) (sq_nonneg _)
    _ = _ := mul_comm ..
  have dn := mul_le_mul_of_nonneg_left density dt.le
  change δ*(δ*(Y:ℝ)) ≤ δ*n at dn
  refine ⟨yb,sp,by change _ ≤ (δ/2)*n; linarith only [root,lin,rp,jl,dn],?_,?_⟩
  · change 8*(S:ℝ)^2*_ < δ^3*n
    calc _ ≤ 8*(L^(M/8))^2*(4*L) := by gcongr
         _ = (32*L^(1+M/4+4*b))*δ^4 := by
           rw [ds,mul_assoc (32:ℝ),←rpow_add lp,←rpow_natCast (L^(M/8)) 2,←rpow_mul lp.le]; push_cast
           rw [show 1+M/4+4*b+-b*4= M/8*2+1 by ring,rpow_add_one lp.ne']; ring
         _ < Y*δ^4 := mul_lt_mul_of_pos_right (hgap.trans_le yl) (pow_pos dt _)
         _ ≤ _ := by simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left density (pow_nonneg dt.le 3)
  · change (S:ℝ)/((δ/2)*Y) ≤ _
    apply (div_le_iff₀ (mul_pos (half_pos dt) yp)).mpr
    have hr := mul_le_mul_of_nonneg_right (hratio.le.trans yl) (rpow_nonneg lp.le (-(M/2)-b))
    rw [mul_assoc,←rpow_add lp,show M/8+b+M/2+(-(M/2)-b)=M/8 by ring,rpow_sub lp] at hr
    change _ ≤ L^(-(M/2))*((L^(-b)/2)*Y)
    rw [rpow_neg lp.le b]; rw [div_eq_mul_inv (L^(-(M/2))) (L^b)] at hr; linarith only [su,hr]

end
end Erdos970.Research.Focus127
