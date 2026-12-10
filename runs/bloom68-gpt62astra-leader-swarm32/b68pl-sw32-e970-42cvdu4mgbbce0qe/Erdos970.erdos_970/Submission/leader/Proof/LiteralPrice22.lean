import Submission.Proof.FinalPrice13
import Submission.Proof.ShelfFiscal17
import Submission.Proof.GammaMertens10
/-! # Arithmetic specialization of the local critical-price theorem.
The wheel, mesh base, sampling clock, prime volumes and sharp radius are the actual
ones of the Selberg launch, with positive surplus chosen before the mesh fineness. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Real Filter Set Finset
open scoped Topology
namespace Erdos970.LiteralPrice22
open Third10 ShelfFiscal17
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
noncomputable abbrev rate : ℝ := exp (-eulerMascheroniConstant)
noncomputable abbrev coeff : ℝ := 541/1000

/-- A small elementary certificate of the strictly positive LP margin. -/
theorem root_margin : 2/(log 2+1/2) < 2 - coeff*rate := by
  have g : (54:ℝ)/100 < eulerMascheroniConstant := by
    have h:=eulerMascheroniSeq_lt_eulerMascheroniConstant 15
    rw [eulerMascheroniSeq] at h
    have r: ((15:ℕ):ℝ)+1 = 2^4 :=by norm_num
    rw [r,Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  have he:=Real.sum_le_exp_of_nonneg (x:=(54:ℝ)/100) (by norm_num) 3
  norm_num [sum_range_succ,Nat.factorial_succ] at he
  norm_num at g
  have h0:=he.trans_lt (Real.exp_lt_exp.mpr g)
  have hr:rate < (594:ℝ)/1000 :=by
    rw [rate,exp_neg,inv_eq_one_div,div_lt_iff₀ (exp_pos _)]
    linarith
  have h1:2/(log 2+1/2)<(1677:ℝ)/1000 :=by rw [div_lt_iff₀ (by linarith [log_two_gt_d9])];linarith [log_two_gt_d9]
  apply h1.trans
  dsimp only [coeff];linarith

/-- Consequence of the true bounded reciprocal Mertens estimate in the exact product convention. -/
theorem volume_limit : Tendsto (fun z:ℕ=>fullV z*log z) atTop (𝓝 rate) := by
 obtain ⟨K,-,hp⟩:= Third10.normalized_price
 have zt : Tendsto (fun z:ℕ=>log z) atTop atTop:=tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have h0:=zt.eventually_gt_atTop (max K 0)
 have hr:0<rate:=exp_pos _
 have posv:∀ᶠ z:ℕ in atTop,0<fullV z:=by
   filter_upwards [h0,eventually_ge_atTop 4] with z hz hk
   have hp' : |rate/fullV z - log z| ≤ K := hp hk
   have pp : 0<rate/fullV z :=by linarith [(abs_le.mp hp').1,(le_max_left K 0).trans_lt hz]
   by_contra! no;exact pp.not_ge (div_nonpos_of_nonneg_of_nonpos hr.le no)
 have m:Tendsto (fun z:ℕ=>(rate/fullV z)/log z) atTop (𝓝 1) :=by
   rw [tendsto_iff_norm_sub_tendsto_zero]
   apply squeeze_zero' (.of_forall (fun _=>norm_nonneg _)) _ (zt.const_div_atTop K)
   filter_upwards [h0,eventually_ge_atTop 4] with z hz hk
   have p:0<log z:=(le_max_right _ _).trans_lt hz
   rw [Real.norm_eq_abs,show rate/fullV z/log z-1=(rate/fullV z-log z)/log z by field_simp,abs_div,abs_of_pos p]
   exact div_le_div_of_nonneg_right (hp hk) p.le
 have h:=(tendsto_const_nhds (x:=rate)).div m one_ne_zero
 rw [div_one] at h
 apply h.congr'
 filter_upwards [posv,h0] with z hv hz
 have p:0<log z:=(le_max_right _ _).trans_lt hz
 change rate/(rate/fullV z/log z)=fullV z*log z
 field_simp

/-- The scale margin, Mertens factors and signed-square budget have no variable/price inputs.
Only the lower bound on the `W`-rough diagonal and the genuine square inequality remain. -/
theorem arithmetic_row : ∃ β>(0:ℝ),4<β*(log 2+1/2) ∧ ∃ε>(0:ℝ),∃δ>(0:ℝ),
    ∀g:ℕ, 0<g → ∀ᶠ Y:ℕ in atTop,∀ S G rem:ℝ,
    let w:=gridW g Y
    (log (Y.sqrt:ℝ)+(1-ε)*log ((w^2:ℕ):ℝ))*fullV (w^2) ≤ G →
    S*G^2 ≤ (Y:ℝ)*fullV (w^2)*G + rem + (541/1000)*((Y:ℝ)*fullV w)*(rate/2)^2 →
    S ≤ 2*(Y:ℝ)/(log Y+β*log (log Y)) ∨ δ*((Y:ℝ)*fullV w)<rem :=by
 obtain ⟨β,hb,hbg,ε,hε,δ,hδ,h⟩:=FinalPrice13.prices (exp_pos (-eulerMascheroniConstant)) root_margin
 refine ⟨β,hb,hbg,ε,hε,δ,hδ,?_⟩
 intro g hg
 have ht:=grid_tends hg
 have ht':Tendsto (fun Y:ℕ=>gridW g Y ^ 2) atTop atTop :=by apply tendsto_atTop_mono _ ht;intro Y;nlinarith
 have hv:=volume_limit.comp ht
 have hV:=volume_limit.comp ht'
 simp only [Function.comp_def,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hV
 have Ltop:Tendsto (fun Y:ℕ=>log (log Y)) atTop atTop :=tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
 have hs:=h atTop _ _ _ _ Ltop (grid_price hg) hv hV
 filter_upwards [hs,eventually_ge_atTop 4] with Y hold hy
 intro S G rem
 dsimp only
 intro diag square_
 apply hold Y S G rem (by exact_mod_cast hy)
 · rw [Real.nat_floor_real_sqrt_eq_nat_sqrt,mul_comm (fullV _)];push_cast at diag ⊢;rw [log_pow] at diag;convert diag using 1; ring
 apply le_trans square_;apply le_of_eq;dsimp [coeff,rate];ring
end Erdos970.LiteralPrice22
