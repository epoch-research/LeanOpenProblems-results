import Submission.Proof.LiteralPrice22

/-! # Radius checks along the integer power-grid at the actual square root -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Real Filter Set
open scoped Topology
namespace Erdos970.BudgetClock22
open ShelfFiscal17
private lemma log_top : Tendsto (fun n:ℕ=>log n) atTop atTop :=tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
private lemma loglog_top : Tendsto (fun n:ℕ=>log (log n)) atTop atTop :=tendsto_log_atTop.comp log_top

/-- All gates for the sharp square, true diagonal and exact prime-survivor rewrite follow
from the factorial wheel clock. `N` need only be positive here; the middle square itself takes `100 ≤ N`. -/
theorem radius {N:ℕ} (hN:0<N) : ∀ᶠ Y:ℕ in atTop,
    let b:=meshBase (500*N) Y
    let W:=b^(1000*N)
    2*(b:ℝ)^2 ≤ log Y.sqrt ∧ log Y.sqrt ≤ (b:ℝ)^(1000*N)/b ∧
    (W:ℝ)^((1000*N:ℕ):ℝ)⁻¹ ≤ log Y.sqrt ∧ W ≤ Y.sqrt :=by
 have hg:0<500*N:=by positivity
 have hgrid:=grid_price hg
 have he1:=hgrid.eventually_const_lt (show (3/4:ℝ)<1 by norm_num)
 have he2:=hgrid.eventually_lt_const (show (1:ℝ)<2 by norm_num)
 have ht:= (mesh_tends hg).eventually_ge_atTop (1000*N)
 filter_upwards [he1,he2,ht,loglog_top.eventually_gt_atTop (2*log 8),
   eventually_ge_atTop 4] with Y h1 h2 hB hL hn
 dsimp only
 let b:=meshBase (500*N) Y
 have gr:gridW (500*N) Y = b^(500*N):=rfl
 rw [gr,Nat.cast_pow,Real.log_pow] at h1 h2
 push_cast at h1 h2 hL
 change 2*log 8<log (log (Y:ℝ)) at hL
 change 1000*N≤b at hB
 have b2:2≤(b:ℝ):=by exact_mod_cast (show 2≤b by omega)
 have bp :=show 0<(b:ℝ) by linarith
 have bl:=Real.log_nonneg (show (1:ℝ)≤b by linarith)
 have Lp :0<log (Y:ℝ):=Real.log_pos (by exact_mod_cast (show 1<Y by omega))
 have lp :0<log (log (Y:ℝ)):=by linarith [Real.log_nonneg (show (1:ℝ)≤8 by norm_num)]
 have lh := (lt_div_iff₀ lp).mp h1
 have hl := (div_lt_iff₀ lp).mp h2
 have Nr :1≤(N:ℝ):=by exact_mod_cast hN
 have nb:= mul_le_mul_of_nonneg_right Nr bl
 have floorlog:=FinalPrice13.log_floor_sqrt (Y:=(Y:ℝ)) (by exact_mod_cast hn)
 rw [Real.nat_floor_real_sqrt_eq_nat_sqrt] at floorlog
 have squar :8*(b:ℝ)^2≤ log Y:=by
   apply (Real.log_le_log_iff (by positivity) Lp).mp
   rw [Real.log_mul (by norm_num) (pow_ne_zero _ bp.ne'),Real.log_pow]
   push_cast;linarith only [hl,hL,nb,bl]
 have floorb :2*(b:ℝ)^2≤log Y.sqrt :=by nlinarith [squar,floorlog]
 have floorpos :0<(Y.sqrt:ℝ) :=by exact_mod_cast Nat.sqrt_pos.mpr (show 0<Y by omega)
 have upper₀: log (Y:ℝ) ≤ (b:ℝ)^(1000*N)/b :=by
   apply (Real.log_le_log_iff Lp (by positivity)).mp
   rw [Real.log_div (pow_ne_zero _ bp.ne') bp.ne',Real.log_pow];push_cast
   linarith only [lh,nb,bl]
 refine ⟨floorb,(Real.log_le_log floorpos (by exact_mod_cast Nat.sqrt_le_self Y)).trans upper₀,?_,?_⟩
 · change ((b^(1000*N):ℕ):ℝ)^((1000*N:ℕ):ℝ)⁻¹ ≤ _
   rw [Nat.cast_pow,←Real.rpow_natCast_mul bp.le, mul_inv_cancel₀ (by exact_mod_cast (show 1000*N≠0 by omega)),Real.rpow_one]
   exact (by nlinarith [sq_nonneg ((b:ℝ)-1)]: (b:ℝ) ≤ 2*(b:ℝ)^2).trans floorb
 · have hlog : log (((b^(1000*N):ℕ):ℝ)) ≤ log Y.sqrt :=by
     rw [Nat.cast_pow,Real.log_pow];push_cast
     have ab:1000*(N:ℝ)≤b:=by exact_mod_cast hB
     have h':=mul_le_mul_of_nonneg_right ab bl
     have h'':=mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos bp) bp.le
     nlinarith only [floorb,h',h'',bp,sq_nonneg (b:ℝ)]
   exact_mod_cast (Real.log_le_log_iff (show 0 < ((b^(1000*N):ℕ):ℝ) by exact_mod_cast Nat.pow_pos (show 0<b by omega)) floorpos).mp hlog
end Erdos970.BudgetClock22
