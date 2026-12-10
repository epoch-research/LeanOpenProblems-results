import Submission.Proof.SmallAP128FourScale
import Submission.Proof.SmallAP128Induce

/-! A fixed ordered-series root repels small L-values of all other primitive
sources. All scale choices below are powers of the varying level. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter DirichletCharacter
open scoped Classical Topology
noncomputable section

/-- For every exponent, one fixed real root in a sufficiently narrow interval
suffices, with an ineffective threshold allowed to depend on its level and location. -/
theorem fixed_root_repulsion {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hc : χ≠1) (cq : χ^2=1)
    {ε d : ℝ} (ep : 0 < ε) (dp : 0 < d) (small : d ≤ 1/1024) (de : 128*d ≤ ε) (root : orderedL χ (1-d)=0) :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], ∀ ψ : DirichletCharacter ℂ r, ψ≠1 → ψ^2=1 → mixed χ ψ≠1 →
      (r:ℝ)^(-ε) ≤  ‖ψ.LFunction 1‖ := by
  let s := 1-d; have ds : d<1 := by linarith only [small]
  let v := min (1/16:ℝ) (ε/8); have vp : 0 < v := lt_min (by norm_num) (by positivity)
  have v₁ : v ≤ 1/16 := min_le_left ..; have v₂ : v ≤ ε/8 := min_le_right ..
  let Z := |scalarZ s|; let C := 6*65^3+2+Z*2*65^2+2*65^2/d+65^2/d
  have coef : 0 < C := by dsimp [C,Z]; positivity
  have Wcap := (isLittleO_log_rpow_rpow_atTop 1 vp).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop q,tendsto_natCast_atTop_atTop.eventually Wcap,
    (tendsto_rpow_atTop vp).comp tendsto_natCast_atTop_atTop |>.eventually_gt_atTop C] with r rr qr wub final
  intro ir ψ hp pq he; by_contra! bad
  let M := r^8; let X := M^8; let A := (X:ℝ)^d/d; let W := 1+log (M:ℝ); let T := ((M+1:ℕ):ℝ)^(-s)
  let V := scalarSum s X; let P := (r:ℝ)^v; let I := (r:ℝ)^(-v)
  have rp : (0:ℝ)<r := Nat.cast_pos.mpr (by omega); have r1 := (Nat.one_lt_cast (α:=ℝ)).mpr rr |>.le
  have pp : 1 ≤ P := one_le_rpow r1 vp.le
  have mpos : 0 < M := pow_pos (by omega) _; have fit : M^3 ≤ X := Nat.pow_le_pow_right mpos (by decide)
  have ub := fixed_root_budget χ ψ (mixed χ ψ) hc hp he cq pq (mixed_apply χ ψ) dp ds root mpos fit
  change 1 ≤ V^3*(T*(2*(q+r+q*r:ℕ)))+(M:ℝ)^3*(2*((X/M^3:ℕ):ℝ)^(-s))+Z*(T*(2*q))*(scalarSum s M)^2 + A*W^2*(‖ψ.LFunction 1‖+2*r/(M+1:ℕ)) at ub
  simp only [rpow_one,norm_of_nonneg (log_nonneg r1),norm_of_nonneg (rpow_nonneg rp.le _),one_mul] at wub
  have L : log r ≤ P := wub
  have Xeq : (X:ℝ)=(r:ℝ)^64 := by dsimp [X,M]; push_cast; ring
  have Meq : (M:ℝ)=(r:ℝ)^8 := by simp [M]
  have ws : W ≤ 65*P := by dsimp [W]; rw [Meq,log_pow]; norm_num only [Nat.cast_ofNat]; linarith only [L,pp]
  have XL : 1+log X ≤ 65*P := by rw [Xeq,log_pow]; norm_num only [Nat.cast_ofNat]; linarith only [L,pp]
  have power : (X:ℝ)^d=(r:ℝ)^(64*d) := by rw [Xeq,←rpow_natCast_mul rp.le]; norm_num
  have vb : V ≤  (r:ℝ)^(64*d)*(65*P) := (scalar_upper dp (pow_pos mpos _)).trans (by rw [power]; gcongr)
  have vm : scalarSum s M ≤  (r:ℝ)^(64*d)*(65*P) := ((sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => (n:ℝ)^(-s)) (Ioc_subset_Ioc_right (Nat.le_self_pow (by decide : 8≠0) M)) (fun _ _ _ => by positivity))).trans vb
  have t : T ≤ (r:ℝ)^(8*(-s)) := by dsimp only [T]; rw [show (8:ℝ)*(-s)=(8:ℕ)*(-s) by norm_num,rpow_natCast_mul rp.le 8,←Meq]; apply rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr mpos) (Nat.cast_le.mpr (Nat.le_succ M)); dsimp only [s]; linarith only [ds]
  have t' : 2*(q+r+q*r:ℕ) ≤ 6*r^2 := by have qrr := Nat.mul_le_mul_right r qr; nlinarith only [qrr,qr,rr,show r ≤ r^2 by exact Nat.le_self_pow (by decide : 2≠0) r]
  have tr : (2:ℝ)*(q+r+q*r:ℕ) ≤ 6*(r:ℝ)^2 := by exact_mod_cast t'
  have generic (x : ℝ) (le : x ≤  -v) : (r:ℝ)^x ≤ I := rpow_le_rpow_of_exponent_le r1 le
  have vpos : 0 ≤ V := sum_nonneg fun _ _ => by positivity
  have Tpos : 0 ≤ T := by dsimp [T]; positivity
  have Vmp : 0 ≤ scalarSum s M := sum_nonneg fun _ _ => by positivity
  have B1 : V^3*(T*(2*(q+r+q*r:ℕ))) ≤ (6*65^3)*I := by
    calc _  ≤  ((r:ℝ)^(64*d)*(65*P))^3*((r:ℝ)^(8*(-s))*(6*(r:ℝ)^2)) := by gcongr
         _ = (6*65^3)*(r:ℝ)^(3*(64*d+v)+8*(-s)+2) := by
           dsimp [P]; rw [show 3*(64*d+v)+8*(-s)+2=(64*d+v)*(3:ℕ)+8*(-s)+2 by push_cast; ring,rpow_add rp _ 2,rpow_two,rpow_add rp _ (8*(-s)),rpow_mul_natCast rp.le,rpow_add rp _ v]; ring
         _  ≤  _ := by apply mul_le_mul_of_nonneg_left (generic _ _) (by positivity); dsimp [s]; linarith only [small,v₁]
  have cut : X/M^3=r^40 := by dsimp [X,M]; rw [show (r^8)^8=r^40*(r^8)^3 by ring,Nat.mul_div_cancel _ (pow_pos mpos _)]
  have B2 : (M:ℝ)^3*(2*((X/M^3:ℕ):ℝ)^(-s)) ≤ 2*I := by
    rw [cut,Nat.cast_pow r 40,←rpow_natCast_mul rp.le,Meq]; calc
      _ = 2*(r:ℝ)^(24+40*(-s)) := by rw [rpow_add rp,rpow_ofNat]; norm_num; ring
      _  ≤  _ := by apply mul_le_mul_of_nonneg_left (generic _ _) (by positivity); dsimp [s]; linarith only [small,v₁]
  have B3 : Z*(T*(2*q))*(scalarSum s M)^2 ≤ (Z*2*65^2)*I := by
    calc _  ≤  Z*((r:ℝ)^(8*(-s))*(2*r))*((r:ℝ)^(64*d)*(65*P))^2 := by gcongr
         _ = (Z*2*65^2)*(r:ℝ)^(8*(-s)+1+(64*d+v)*2) := by
           dsimp [P]; rw [rpow_add rp _ ((64*d+v)*2),show (64*d+v)*2=(64*d+v)*(2:ℕ) by norm_num,rpow_mul_natCast rp.le,rpow_add rp _ v,rpow_add rp _ 1,rpow_one]; ring
         _  ≤  _ := by apply mul_le_mul_of_nonneg_left (generic _ _) (by dsimp [Z]; positivity); dsimp [s]; linarith only [small,v₁]
  have wb : A*W^2 ≤ ((r:ℝ)^(64*d)/d)*(65*P)^2 := by dsimp only [A]; rw [power]; gcongr
  have part {x : ℝ} {b : ℝ} (xp : 0 ≤ x) (ubx : x ≤ b*(r:ℝ)^(-7:ℝ)) : A*W^2*x ≤  (b*65^2/d)*I := by
    have bn : 0 ≤ b := nonneg_of_mul_nonneg_left (xp.trans ubx) (rpow_pos_of_pos rp _)
    calc _  ≤  ((r:ℝ)^(64*d)/d)*(65*P)^2*(b*(r:ℝ)^(-7:ℝ)) := mul_le_mul wb ubx xp (by dsimp [P]; positivity)
         _ = (b*65^2/d)*(r:ℝ)^(64*d+v*2-7) := by dsimp [P]; rw [sub_eq_add_neg,rpow_add rp _ (-7),rpow_add rp _ (v*2),show v*2=v*(2:ℕ) by norm_num,rpow_mul_natCast rp.le]; ring
         _  ≤  _ := by apply mul_le_mul_of_nonneg_left (generic _ _) (by positivity); linarith only [small,v₁]
  have trunc : 2*(r:ℝ)/(M+1:ℕ) ≤ 2*(r:ℝ)^(-7:ℝ) := by
    rw [rpow_neg rp.le,rpow_ofNat]; push_cast; rw [Meq]; field_simp; linarith
  have B4 := part (by positivity) trunc
  have B5 : A*W^2*‖ψ.LFunction 1‖ ≤ (65^2/d)*I := by
    calc _  ≤  ((r:ℝ)^(64*d)/d)*(65*P)^2*(r:ℝ)^(-ε) := mul_le_mul wb bad.le (norm_nonneg _) (by dsimp [P]; positivity)
         _ = (65^2/d)*(r:ℝ)^(64*d+v*2-ε) := by dsimp [P]; rw [sub_eq_add_neg,rpow_add rp _ (-ε),rpow_add rp _ (v*2),show v*2=v*(2:ℕ) by norm_num,rpow_mul_natCast rp.le]; ring
         _  ≤  _ := by apply mul_le_mul_of_nonneg_left (generic _ _) (by positivity); linarith only [v₂,de,ep]
  have ender : 1 ≤ C*I := by rw [mul_add] at ub; dsimp only [C]; linarith only [ub,B1,B2,B3,B4,B5]
  have ip : I=1/P := by dsimp only [I,P]; rw [rpow_neg rp.le,one_div]
  rw [ip,mul_one_div,le_div_iff₀ (zero_lt_one.trans_le pp)] at ender
  change C < P at final; linarith only [ender,final]

end
end Erdos970.Research.SmallAP128
