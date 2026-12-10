import Submission.Proof.Affine128Rankin
import Submission.Proof.Owners128Scales
import Submission.Proof.LowRepair30

/-! # Discarding stopped large smooth parts and the actual defect progressions -/
namespace Erdos970.Research.Affine128
open Finset Real Filter Brun Brun.Edge.Buffer.Joint.PrivateIndices27
open scoped Classical
noncomputable section

def valAt (b : ℕ) (c i : ℤ) := (b:ℤ)*i+c

theorem val_injective {b : ℕ} (bp : 0<b) (c : ℤ) : Function.Injective (valAt b c) := by
  intro i j h; exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr bp.ne') (add_right_cancel h)

private theorem one_class {b d : ℕ} (cp : b.Coprime d) (c i : ℤ) :
    d ∣ (valAt b c i).natAbs ↔ Int.ModEq d i (pulled (fun _ => -c) b d) := by
  rw [← physical_modEq_iff cp,← Int.natCast_dvd,Int.modEq_iff_dvd]
  rw [show -c-(b:ℤ)*i = -valAt b c i by unfold valAt; ring,Int.dvd_neg]

/-- One boundary error per *stopped* divisor, not per possible full smooth part. -/
theorem divisor_cap {A : Finset ℤ} {l c : ℤ} {b d n : ℕ} (hd : 0<d) (cp : b.Coprime d)
    (inside : A⊆Ico l (l+n)) : ((A.filter fun i => d∣(valAt b c i).natAbs).card:ℝ) ≤ (n:ℝ)/d+1 := by
  let r := pulled (fun _ => -c) b d
  have sub : A.filter (fun i => d∣(valAt b c i).natAbs) ⊆ (Ico l (l+n)).filter (fun i => Int.ModEq d i r) :=
    fun i hi => mem_filter.mpr ⟨inside (mem_filter.mp hi).1,(one_class cp c i).mp (mem_filter.mp hi).2⟩
  apply (Nat.cast_le.mpr (card_le_card sub)).trans
  rw [Int.Ico_filter_modEq_eq,card_map,show l+n-r=l-r+n by ring]
  have he : liv ∅ d (l-r) n = (Ico (l-r) (l-r+n)).filter (fun i => (d:ℤ)∣i) := by ext i; simp [liv,← Int.natAbs_dvd_natAbs]
  rw [← he]; have h := (abs_le.mp (approx_empty d hd (by simp) (l-r) n)).2; simp [vol] at h; linarith

/-- Actual rows removed for the (possibly small) designated defect primes.
`LowRepair30.cell_cap` restores the one omitted sieve prime at cost at most 2. -/
theorem defect_cap {A : Finset ℤ} {F : Finset ℕ} {l c : ℤ} {b n Q : ℕ} {X : ℝ}
    (inside : A⊆Ico l (l+n)) (avoids : ∀ i∈A,∀ q∈Nat.primesLE Q, ¬(q:ℤ)∣i)
    (hF : ∀ q∈F,q.Prime ∧ b.Coprime q) (hx : 1<X) (level : ⌊sqrt X⌋₊≤Q) (lg : 1≤log X) :
    ((A.filter fun i => ∃ q∈F,q∣(valAt b c i).natAbs).card:ℝ) ≤
      (4*n/log X)*(∑ q∈F,(q:ℝ)⁻¹)+F.card*(520*X/(log X)^2) := by
  have eqn : A.filter (fun i => ∃ q∈F,q∣(valAt b c i).natAbs) = RepairCells30.served A F (pulled (fun _ => -c) b) := by
    ext i; simp only [RepairCells30.served,mem_filter]; apply and_congr_right; intro _
    exact exists_congr fun q => and_congr_right fun hq => one_class (hF q hq).2 c i
  rw [eqn]; exact LowRepair30.served_cap inside avoids (fun q hq => (hF q hq).1) hx level lg _

/-- Fixed log powers are allowed in the head, but not in the error coefficient
of the trial rows. The large-smooth error is smaller than *any* fixed log power. -/
theorem smooth_reciprocal (C D : ℕ) : ∀ᶠ N : ℝ in atTop,
    let L := log N; let Y := L^C; let W := N^(1/200:ℝ)/Y
    ∀ E S : Finset ℕ, (∀ q∈E,q.Prime ∧ (q:ℝ)≤Y) →
      (∀ d∈S, d∈Nat.factoredNumbers E ∧ W≤(d:ℝ)) → ∑ d∈S,(d:ℝ)⁻¹ ≤ (L^D)⁻¹ := by
  let θ : ℝ := 1/(4*((C:ℝ)+1)); have tp : 0<θ := by dsimp [θ]; positivity
  have ct : (C:ℝ)*θ ≤ 1/4 := by dsimp [θ]; field_simp; linarith
  have tsmall : θ≤1/2 := by dsimp [θ]; rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) C]
  let K : ℝ := 4*(1+C)+D+C*θ
  have kp : 0<K := by dsimp [K]; positivity
  have sublog := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : 0<(1/4:ℝ))).bound (by norm_num : (0:ℝ)<1)
  have bound := (tendsto_rpow_atTop (by norm_num : 0<(1/2:ℝ))).eventually_ge_atTop (200*K/θ)
  filter_upwards [eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,tendsto_log_atTop.eventually sublog,tendsto_log_atTop.eventually bound] with N big hL ell margin
  intro L Y W E S e ds
  have np := zero_lt_one.trans big; have lp : 0<L := zero_lt_one.trans_le hL
  have el : 0≤log L := log_nonneg hL
  change ‖(log L)^(1:ℝ)‖ ≤ 1*‖L^(1/4:ℝ)‖ at ell
  rw [rpow_one,norm_of_nonneg el,norm_of_nonneg (rpow_nonneg lp.le _),one_mul] at ell
  have yp : 0<Y := pow_pos lp _; have wp : 0<W := div_pos (rpow_pos_of_pos np _) yp
  have bill := rankin (fun q hq => (e q hq).1) (fun q hq => (e q hq).2) (one_le_pow₀ hL) wp tp tsmall ds
  apply bill.trans
  rw [← exp_log (inv_pos.mpr (pow_pos lp D)),←exp_log (rpow_pos_of_pos wp θ),←exp_sub,exp_le_exp,log_inv,log_pow,log_rpow wp,log_div (rpow_pos_of_pos np _).ne' yp.ne',log_rpow np,log_pow]
  rw [log_pow]
  change 4*Y^θ*(1+(C:ℝ)*log L)-θ*((1/200:ℝ)*L-(C:ℝ)*log L) ≤ -((D:ℝ)*log L)
  have eqn : Y^θ=L^((C:ℝ)*θ) := by dsimp [Y]; rw [←rpow_natCast_mul lp.le]
  let Z := L^(1/4:ℝ); have z1 : 1≤Z := one_le_rpow hL (by norm_num); have zp := zero_lt_one.trans_le z1
  have yy : Y^θ≤Z := eqn ▸ rpow_le_rpow_of_exponent_le hL ct
  have zz : Z*Z=L^(1/2:ℝ) := by dsimp [Z]; rw [← rpow_add lp]; norm_num
  have sq : L^(1/2:ℝ)*L^(1/2:ℝ)=L := by rw [←rpow_add lp]; norm_num
  have en : log L≤L^(1/2:ℝ) := ell.trans (rpow_le_rpow_of_exponent_le hL (by norm_num))
  have b1 : 1+(C:ℝ)*log L ≤ (1+C)*Z := by nlinarith only [z1,mul_le_mul_of_nonneg_left ell (Nat.cast_nonneg (α:=ℝ) C)]
  have cost := mul_le_mul yy b1 (by positivity) zp.le
  have room := mul_le_mul_of_nonneg_right ((div_le_iff₀ tp).mp margin) (rpow_nonneg lp.le (1/2:ℝ))
  change 200*K*L^(1/2:ℝ) ≤ L^(1/2:ℝ)*θ*L^(1/2:ℝ) at room
  dsimp only [K] at room; rw [mul_right_comm _ θ,sq] at room
  have cd := mul_le_mul_of_nonneg_left en (mul_nonneg (Nat.cast_nonneg C) tp.le)
  have dd := mul_le_mul_of_nonneg_left en (Nat.cast_nonneg (α:=ℝ) D)
  nlinarith only [cost,zz,room,cd,dd,congrArg (fun x : ℝ => (1+C)*x) zz]

end
end Erdos970.Research.Affine128

namespace Erdos970.Research.Affine128
open Finset Real Filter Brun
open scoped Classical
noncomputable section

/-- Uniform smooth-row deletion: `d ≤ N^.005 ≤ H` absorbs the absolute
rounding price per divisor. No density is required on any stopped subrow. -/
theorem smooth_deletion (C : ℕ) : ∀ᶠ N : ℝ in atTop, let L := log N; let Y := L^C; let U := N^(1/200:ℝ)
    ∀ (S : Finset ℤ) (E : Finset ℕ) (b n : ℕ) (l c : ℤ) (H : ℝ), S⊆Ico l (l+n) →
    (n:ℝ)≤2*H → U≤H → (∀ q∈E,q.Prime ∧ (q:ℝ)≤Y ∧ ¬q∣b) →
    ((S.filter fun i => U < (smallPart E (valAt b c i).natAbs:ℝ)).card:ℝ) ≤ 3*H/L^2 := by
  filter_upwards [smooth_reciprocal C 2,tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ)] with N tail lp big
  intro L Y U S E b n l c H ins len UH e
  let D := (Icc 1 ⌊U⌋₊).filter (fun d : ℕ => d∈Nat.factoredNumbers E ∧ U/Y≤(d:ℝ))
  let cell (d : ℕ) := S.filter (fun i => d∣(valAt b c i).natAbs)
  have u1 : 1≤U := one_le_rpow big (by norm_num); have yp : 1≤Y := one_le_pow₀ lp
  have cover : S.filter (fun i => U<(smallPart E (valAt b c i).natAbs:ℝ)) ⊆ D.biUnion cell := by
    intro i hi; obtain ⟨hs,hi⟩ := mem_filter.mp hi
    let v := (valAt b c i).natAbs
    have vn : v≠0 := by rintro h; change U < (smallPart E v:ℝ) at hi; simp [h,smallPart] at hi; linarith
    obtain ⟨d,hd,supp,lo,up⟩ := stop_divisor (small_support E v) u1 yp (fun q hq => (e q hq).2.1) hi
    refine mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero supp.1,Nat.le_floor up⟩,supp,lo.le⟩,mem_filter.mpr ⟨hs,hd.trans ?_⟩⟩
    exact ⟨roughPart E v,(split_parts E vn).symm⟩
  have terms (d) (hd : d∈D) : ((cell d).card:ℝ) ≤ (3*H)*(d:ℝ)⁻¹ := by
    obtain ⟨hd',supp,_⟩ := mem_filter.mp hd; obtain ⟨dp,du⟩ := mem_Icc.mp hd'
    have cp : b.Coprime d := Nat.coprime_of_dvd fun q pq qb qd => (e q (Nat.primeFactors_subset_of_mem_factoredNumbers supp (pq.mem_primeFactors qd supp.1))).2.2 qb
    have dr : (0:ℝ)<d := Nat.cast_pos.mpr dp
    have le : (d:ℝ)≤H := ((Nat.le_floor_iff (zero_le_one.trans u1)).mp du).trans UH
    apply (divisor_cap dp cp ins).trans; rw [←div_eq_mul_inv,div_add_one dr.ne',div_le_div_iff_of_pos_right dr]; linarith
  have mass := tail E D (fun q hq => ⟨(e q hq).1,(e q hq).2.1⟩) (fun d hd => (mem_filter.mp hd).2)
  calc
    _ ≤ ∑ d∈D,((cell d).card:ℝ) := by exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ d∈D,(3*H)*(d:ℝ)⁻¹ := sum_le_sum terms
    _ ≤ _ := by rw [←mul_sum,div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left mass (by linarith only [u1,UH])

end
end Erdos970.Research.Affine128
