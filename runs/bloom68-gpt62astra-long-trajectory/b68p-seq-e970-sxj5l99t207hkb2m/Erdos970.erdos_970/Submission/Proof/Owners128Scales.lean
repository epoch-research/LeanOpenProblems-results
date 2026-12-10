import Submission.Proof.Supply126

/-! # Fixed parameter schedule and uniform conversion from `N/P` to `N/p`

The gain is priced using the requested mass `ε`, not the mass of the full
veto bank. `M₀` does not depend on the earlier sparse loss or on the band. -/
namespace Erdos970.Research.Owners128
open Finset Real Filter Supply126
open scoped Topology
noncomputable section

/-- Set the aperture first; there is no upper cap on the fixed `M` afterwards. -/
theorem schedule {K ε : ℝ} (hK : 0≤K) (hε : 0<ε) :
    ∃ (A b α B : ℝ) (r : ℕ) (M₀ : ℝ), 0<M₀ ∧ 10≤A ∧ K+12 ≤ ε*A/512 ∧ 6*A+5<b ∧
      3*A+4≤α ∧ b+1<α ∧ 0<B ∧ 40*(r:ℝ) ≤ log B ∧ 0<r ∧ 500*b≤r ∧
      ∀ M ≥ M₀, 4*A+b<M ∧ α≤M ∧ α*B≤M ∧ 100*b+10<M := by
  obtain ⟨n,hn,amp⟩ := choose_aperture K (show 0<ε/512 by positivity)
  let A := (n:ℝ); let b := signalLoss A; let α := lowerSlot A; let r := order A; let B := span A
  have ha : 10≤A := by dsimp [A]; exact_mod_cast hn
  have ba : b=7*A+30 := rfl
  have al : α=20*(A+b+10) := rfl
  have large : 500*(b+1)≤(r:ℝ) := Nat.le_ceil _
  have rp : 0<r := Nat.cast_pos.mp (by linarith only [large,ba,ha] : 0<(r:ℝ))
  have bp : 0<B := exp_pos _
  refine ⟨A,b,α,B,r,1+max (max (4*A+b) α) (max (α*B) (100*b+10)),?_,ha,?_,by linarith only [ha,ba],
    by linarith only [al,ba,ha],by linarith only [al,ba,ha],bp,by simp [B,span,r],rp,by linarith only [large],?_⟩
  · have le := (le_max_left (4*A+b) α).trans (le_max_left _ (max (α*B) (100*b+10)))
    linarith only [le,ha,ba]
  · change K+12≤ε*(n:ℝ)/512
    linarith only [amp,hK]
  · intro M hm
    have l := le_max_left (max (4*A+b) α) (max (α*B) (100*b+10))
    have u := le_max_right (max (4*A+b) α) (max (α*B) (100*b+10))
    exact ⟨by linarith only [hm,l,le_max_left (4*A+b) α],by linarith only [hm,l,le_max_right (4*A+b) α],
      by linarith only [hm,u,le_max_left (α*B) (100*b+10)],by linarith only [hm,u,le_max_right (α*B) (100*b+10)]⟩

/-- A fixed log power is strictly below any positive power, with any fixed
multiplicative allowance. Also used to certify installation of *all* targets. -/
theorem log_power_gap (k : ℝ) {s : ℝ} (hs : 0<s) :
    ∀ᶠ N : ℝ in atTop, 2*(log N)^k < N^s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop k hs).bound (by norm_num : (0:ℝ)<1/4),eventually_gt_atTop (1:ℝ)] with N h big
  have np := zero_lt_one.trans big
  simp only [Real.norm_of_nonneg (rpow_nonneg (log_pos big).le _),Real.norm_of_nonneg (rpow_nonneg np.le _)] at h
  linarith only [h,rpow_pos_of_pos np s]

/-- Supply's mass bounds are on `H=N/P`. This pays the at-most-`log 2`
difference to `log t`, proves the upper ceiling as well as the lower gain,
and pays the exact taper term of `Rich`. Uniform for every dyad in the band. -/
theorem row_margins {K ε A : ℝ} (ha : 0<A) (amp : K+12≤ε*A/512) (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, let L := log N; let ℓ := log L
      ∀ (P p : ℕ) (G : ℝ), 0<P → P≤p → p<2*P → (P:ℝ) ≤ sqrt N →
        let H := N/P; let t := N/p
        log H/2-10*ℓ+ε*A*ℓ/512 ≤ G → G ≤ log H/2 + A*ℓ + C →
        1<t ∧ log t/2+(K+2)*ℓ ≤ G ∧ G ≤ log t ∧ 8/L^3 ≤ ℓ/log t := by
  have rate := isLittleO_log_id_atTop.bound (show (0:ℝ)<1/(8*A) by positivity)
  filter_upwards [tendsto_log_atTop.eventually rate,tendsto_log_atTop.eventually_ge_atTop (8*(C+log 2)),
    tendsto_log_atTop.eventually_ge_atTop 8,tendsto_log_atTop.eventually (tendsto_log_atTop.eventually_ge_atTop 1),
    eventually_gt_atTop (1:ℝ)] with N sm tar big ell np'
  let L := log N; let ℓ := log L
  change ‖ℓ‖ ≤ 1/(8*A)*‖L‖ at sm
  change 1≤ℓ at ell; change 8≤L at big; change 8*(C+log 2)≤L at tar
  have lp : 0<L := by linarith only [big]
  have ep := zero_lt_one.trans_le ell
  rw [Real.norm_of_nonneg ep.le,Real.norm_of_nonneg lp.le] at sm
  have sm' := mul_le_mul_of_nonneg_left sm ha.le
  rw [show A*(1/(8*A)*L)=L/8 by field_simp] at sm'
  dsimp only; intro P p G pp lo hi pupper low upper
  have np := zero_lt_one.trans np'
  have pp' : 0<(P:ℝ) := Nat.cast_pos.mpr pp
  have ppos := pp'.trans_le (Nat.cast_le.mpr lo)
  have lP : log (P:ℝ) ≤ L/2 := (log_le_log pp' pupper).trans_eq (log_sqrt np.le)
  have lp₂ := log_le_log ppos (show (p:ℝ) ≤ 2*P by exact_mod_cast hi.le)
  rw [log_mul (by norm_num) pp'.ne'] at lp₂
  have tlog : log (N/p) = L-log (p:ℝ) := log_div np.ne' ppos.ne'
  have hlog : log (N/P) = L-log (P:ℝ) := log_div np.ne' pp'.ne'
  have hcmp := log_le_log pp' (Nat.cast_le.mpr lo)
  have tl : 0<log (N/p) := by linarith only [big,lp₂,tlog,lP,log_two_lt_d9]
  have t1 := (log_pos_iff (div_pos np ppos).le).mp tl
  have up : log (N/p) ≤ L := by linarith only [tlog,log_natCast_nonneg p]
  have hprice := mul_le_mul_of_nonneg_right amp ep.le
  refine ⟨t1,by linarith only [hprice,low,hlog,tlog,hcmp],by linarith only [upper,sm',tar,lP,lp₂,tlog,hlog],?_⟩
  change 8/L^3 ≤ ℓ/log (N/p)
  rw [div_le_div_iff₀ (pow_pos lp _) tl]
  have sq : 8≤L^2 := by nlinarith only [big,sq_nonneg (L-4)]
  nlinarith only [mul_le_mul_of_nonneg_right sq lp.le,up,mul_le_mul_of_nonneg_right ell (pow_nonneg lp.le 3)]

end
end Erdos970.Research.Owners128
