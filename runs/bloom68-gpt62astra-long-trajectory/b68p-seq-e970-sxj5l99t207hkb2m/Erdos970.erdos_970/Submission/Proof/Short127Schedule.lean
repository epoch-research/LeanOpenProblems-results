import Submission.Proof.Short127Veto

/-! # Actual radius, log-power schedule and subpower input

All constants are fixed before the dyad or its masks. Only one small fixed slice
`exp(η log N)` of the initial subpower control is required. -/
namespace Erdos970.Research.Short127
open Finset Real Filter ClassSmooth126
noncomputable section

/-- Natural exponent envelope for the target lower cutoff and the output. -/
def exponent (b z A : ℝ) := ⌈max 4 (max b (max (z+1) (4*A+1)))⌉₊

/-- (9) for the original physical rational, including the primitive denominator
and defect readouts. `B` bounds the fixed constants, `z` the coefficient-sup
log exponent, `b` the inverse signal exponent, `A` the `W` exponent. Taking
`8η=.47` works throughout the indicated owner band. -/
theorem scheduled (B b z A η : ℝ) (hp : 0<η) (ha : 0≤A) : ∀ᶠ L : ℝ in atTop,
    let e := exponent b z A
    ∀ G : Group, 0<G.N → log G.N=L → G.b=radius G.N L → G.l=7 →
      8*η*L≤log G.P → (G.D:ℝ)≤exp (η*L) → |(G.F:ℝ)|/G.N≤exp (η*L) →
      (G.C:ℝ)≤B → (G.P:ℝ)/G.H.card≤B*L → (∑ k ∈ G.T, ‖G.coeff k‖)≤B →
      (∀ k ∈ G.T, ‖G.coeff k‖ ≤ B*L^z/G.K) → L^(20*e)≤G.K →
      (G.P:ℝ)*G.m*G.K≤G.N*(B*L^(2*A)) → (G.h.natAbs:ℝ)≤L^(4*A) → G.Signal (L^(-b)) →
      (G.D:ℝ)≤L^(20*e) ∧ 1+|(G.F:ℝ)|/G.N≤L^(20*e) ∧ (G.F.den:ℝ)≤L^(21*e) ∧
      G.E ≤ 20/(G.N:ℝ)^(5*η) ∧ G.F.den ∣ G.h.natAbs*G.D ∧ ∀ t : ℕ, t.Prime → t ∣ G.m → ¬(t:ℤ) ∣ G.h → ¬(t:ℤ) ∣ G.F.num-G.F.den*(G.R%G.m:ℕ) → t ∣ G.D := by
  let e := exponent b z A
  have ceil := Nat.le_ceil (max 4 (max b (max (z+1) (4*A+1))))
  change _ ≤ (e:ℝ) at ceil
  have e4 : 4≤(e:ℝ) := (le_max_left ..).trans ceil
  have eb : b≤(e:ℝ) := (le_max_left ..).trans ((le_max_right ..).trans ceil)
  have ez : z+1≤(e:ℝ) := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ceil))
  have ea : 4*A+1≤(e:ℝ) := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ceil))
  filter_upwards [exp_room e η hp,eventually_ge_atTop (20000:ℝ),eventually_ge_atTop B] with L room big bl
  dsimp only; intro G np logN rad depth band D0 F0 c0 dense mass sup K0 vol mode signal
  let X := L^e; let u := exp (η*L); let δ := L^(-b); let Z := B*L^z/G.K
  have hl : 1≤L := by linarith
  have lp := zero_lt_one.trans_le hl
  have pp := G.pp; have kp := G.kp; have mp := G.mp
  have x3 : L^3≤X := pow_le_pow_right₀ hl (by exact_mod_cast (show (3:ℝ)≤e by linarith))
  have four : 4≤e := by exact_mod_cast e4
  have lx : L≤X := le_self_pow₀ hl (by omega)
  have x1 := hl.trans lx; have xp := lp.trans_le lx; have x100 : 100≤X := by linarith
  have bn : 0≤B := (sum_nonneg (s:=G.T) fun k _ => norm_nonneg (G.coeff k)).trans mass
  have cX := c0.trans (bl.trans lx); have bX := bl.trans lx
  have rX : (G.P:ℝ)/G.H.card ≤ X := dense.trans (by calc B*L ≤ L^2 := by rw [sq]; gcongr
                                                         _ ≤ X := pow_le_pow_right₀ hl (by exact_mod_cast (show (2:ℝ)≤e by linarith)))
  have zX : Z*G.K≤X := by dsimp [Z]; rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr kp.ne')]; exact absorb hl bl ez
  have δpos : 0<δ := rpow_pos_of_pos lp _
  have dlow : 1/X ≤ δ := by
    dsimp only [δ]; rw [rpow_neg lp.le,one_div]; apply inv_anti₀ (rpow_pos_of_pos lp _); dsimp only [X]; rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le hl eb
  have vbound : 24*(1+G.V) ≤ X := by
    dsimp only [Group.V,lip]; rw [rad,depth]; norm_num only [Nat.reduceAdd,Nat.cast_ofNat]
    have hh := radius_width_ratio (N:=G.N) 8 np hl
    have p3 := one_le_pow₀ hl (n:=3)
    have p4 := pow_le_pow_right₀ hl (show 4≤e by exact_mod_cast e4)
    dsimp only [X]; nlinarith only [hh,mul_nonneg (pow_nonneg lp.le 3) (sub_nonneg.mpr big),p3,p4]
  have v0 : 0≤G.V := by unfold Group.V lip; positivity
  have vX : G.V≤X := by linarith
  have volX : (G.P:ℝ)*G.m*G.K ≤ G.N*X := vol.trans (mul_le_mul_of_nonneg_left (absorb hl bl (by linarith only [ha,ea] : 2*A+1≤(e:ℝ))) (Nat.cast_nonneg _))
  have ku : X^20 ≤ (G.K:ℝ) := by simpa only [X,← pow_mul,Nat.mul_comm e] using K0
  have ru : 20*X^6≤u := room
  have px : X≤u := (le_self_pow₀ x1 (by decide : 6≠0)).trans (by linarith only [ru,pow_nonneg xp.le 6])
  have pu : u^8≤(G.P:ℝ) := by
    rw [← exp_log (Nat.cast_pos.mpr pp : (0:ℝ)<G.P)]; dsimp only [u]; rw [← exp_nat_mul]; apply exp_le_exp.mpr; norm_num; linarith only [band]
  have cut := G.signal_cut mass signal; rw [rad] at cut
  have price := rate_cut (F:=(G.F:ℝ)) np pp mp kp hl δpos cut
  have pol : B*(G.C:ℝ)*L^3/δ≤u := by
    apply le_trans _ ru; rw [div_le_iff₀ δpos]; have h1 : 1≤δ*X := by have h := (div_le_iff₀ xp).mp dlow; linarith only [h]
    calc _ ≤ X*X*X := mul_le_mul (mul_le_mul bX cX (Nat.cast_nonneg _) xp.le) x3 (pow_nonneg lp.le 3) (by positivity)
         _ ≤ (20*X^5)*(δ*X) := by
           apply le_trans _ (le_mul_of_one_le_right (by positivity : 0≤20*X^5) h1)
           nlinarith only [pow_le_pow_right₀ x1 (show 3≤5 by decide),pow_nonneg xp.le 5]
         _ = _ := by ring
  have ymax : G.Y≤u^2 := price.trans (by rw [sq]; exact mul_le_mul F0 pol (by positivity) (exp_pos _).le)
  have y0 : 0≤G.Y := by unfold Group.Y rate; positivity
  obtain ⟨res,em,power⟩ := error_margin x1 (show 2≤u by linarith only [px,x100]) px pu (Nat.cast_nonneg _) D0 v0 vX y0 ymax ru
  have ⟨D,height⟩ := G.envelope x100 np dlow signal mass bX (show 0≤Z by dsimp [Z]; positivity) sup zX rX cX ku vbound volX em res
  have u5 : u^5 = (G.N:ℝ)^(5*η) := by
    rw [rpow_def_of_pos (Nat.cast_pos.mpr np),logN]; dsimp only [u]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have powerSave : G.E ≤ 20/(G.N:ℝ)^(5*η) := power.trans_eq (by rw [u5])
  have fact := conductor_facts G.F G.β ((G.R%G.m:ℕ):ℤ) G.m G.h (by simpa only [Int.cast_natCast] using G.chart)
  have ph : (G.h.natAbs:ℝ)≤X := mode.trans (by dsimp [X]; rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le hl (by linarith))
  have bd : (G.F.den:ℝ)≤X^21 := calc
    _ ≤ (G.h.natAbs:ℝ)*G.D := by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr G.hn) G.q.den_pos) fact.2.1
    _ ≤ X*X^20 := mul_le_mul ph D (Nat.cast_nonneg _) xp.le
    _ = _ := by ring
  exact ⟨by simpa only [X,← pow_mul,Nat.mul_comm e] using D,by simpa only [X,← pow_mul,Nat.mul_comm e] using height,
    by simpa only [X,← pow_mul,Nat.mul_comm e] using bd,powerSave,fact.2⟩

end
end Erdos970.Research.Short127
