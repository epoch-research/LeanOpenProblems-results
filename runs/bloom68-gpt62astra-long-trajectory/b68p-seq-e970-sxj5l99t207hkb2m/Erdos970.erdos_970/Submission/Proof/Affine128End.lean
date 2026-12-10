import Submission.Proof.Affine128Choose
import Submission.Proof.Affine128Sum
import Submission.Proof.Affine128Remove
import Submission.Proof.Affine128SW

/-! # Exclusion of one matched, individually sharp official owner -/
namespace Erdos970.Research.Affine128
open Finset Real Filter Coherent128 Supply126 Owners128 LinePack125 Brun.Edge.Buffer.Joint.PrivateIndices27
open scoped Classical
noncomputable section

/-- Uniform before the translate, installed modulus, focus, and individual owner.
The tolerance `1/100000` is independent of *both* height and head log powers. -/
theorem private_upper_of_distribution (sw : SW) (J C : ℕ) : ∀ᶠ x : ℕ in atTop,
    ∀ (n : ℕ) (a : ℤ) (f : ℚ) (p : ℕ), p.Prime → Nat.primesLE x⊆n.primeFactors →
    (area x)^v₀ ≤ (p:ℝ) → (p:ℝ) ≤ (area x)^w₀ → Matches f p (-(a:ZMod p)) →
    (f.den:ℝ)≤(logs x)^J → 1+|(f:ℝ)|/area x≤(logs x)^J →
    mismatch a f ((logs x)^C) ((area x)^u₀)≤tolerance →
    let H := area x/p; ((sites x n a p).card:ℝ) < (3/2)*H/log H := by
  let D := 2*J+4
  have powgap (k : ℕ) : ∀ᶠ N : ℝ in atTop, (log N)^k < N^u₀ := by
    filter_upwards [log_power_gap k (show 0<u₀ by norm_num),eventually_gt_atTop (1:ℝ)] with N h big
    rw [rpow_natCast] at h; linarith only [h,pow_nonneg (log_pos big).le k]
  filter_upwards [square_tendsto.eventually (last_upper sw (by norm_num : 0<(1/100:ℝ)) C J D),
    square_tendsto.eventually (eventually_room J 0),square_tendsto.eventually (smooth_deletion C),
    square_tendsto.eventually pair_bank,square_tendsto.eventually (powgap C),square_tendsto.eventually (powgap J),
    (tendsto_log_atTop.comp square_tendsto).eventually_ge_atTop 10000000] with x headcap room smooth pair gy gb logbig
  intro n a f p hp full lower upper hit den height loss
  let N := area x; let L := logs x; let H := N/p; let z := N^u₀; let U := N^(1/200:ℝ)
  let X := H*(L^J)^2; let W := N^(505/1000:ℝ); let Z := N^(1/2:ℝ)
  let b := f.den; let c := intercept a f p; let Y := L^C
  let F := misses a f Y z; let E := head Y b c; let P := band N u₀ (266/1000)
  let S := indices x n a p; let G := kept S E F b c W U
  let left := lo a p; let right := hi x a p
  have r : Room N p H L z U X J 0 := room p lower upper
  have big : 1<N := r.big; have np := zero_lt_one.trans big; have lp : 0<L := log_pos big
  have zp : 0<z := rpow_pos_of_pos np _; have yp : 0≤Y := pow_nonneg lp.le _
  have bp : 0<b := f.den_pos
  have h1 : 1≤H := (one_le_rpow big.le (by norm_num : 0≤(52/100:ℝ))).trans r.Hlow
  have gp : 0<H := zero_lt_one.trans_le h1
  have u1 : 1≤U := one_le_rpow big.le (by norm_num)
  have zx : z≤(x:ℝ) := (rpow_le_rpow_of_exponent_le big.le (by norm_num : u₀≤1/2)).trans_eq ((sqrt_eq_rpow (x:=N)).symm.trans (by simp [N,sqrt_sq]))
  have zowner : z<(p:ℝ) := (rpow_lt_rpow_of_exponent_lt big (by norm_num : u₀<v₀)).trans_le lower
  have gy' : Y<z := gy; have bz : (b:ℝ)<z := den.trans_lt gb
  have es {q} (h : q∈E) := (head_spec yp).mp h
  have read : Reading E G b := by
    apply Reading.mk (fun q h => ⟨(es h).1,(es h).2.2.1⟩)
    · intro i h q hq; have hqz := (es hq).2.1.trans gy'.le
      exact index_free (mem_filter.mp h).1 full (es hq).1 (Nat.cast_le.mp (hqz.trans zx)) (Nat.cast_lt.mp (hqz.trans_lt zowner)).ne
    · intro i h; apply Nat.coprime_of_dvd; intro q pr dv db
      have hd := (Nat.mem_primeFactors.mpr ⟨pr,db,(rad_pos b).ne'⟩); rw [rad_factors] at hd
      have hq := (by exact_mod_cast Nat.le_of_mem_primeFactors hd : (q:ℝ)≤b).trans_lt bz
      exact index_free (mem_filter.mp h).1 full pr (Nat.cast_le.mp (hq.le.trans zx)) (Nat.cast_lt.mp (hq.trans zowner)).ne dv
  have bank (q) (hq : q∈P) : q.Prime ∧ ¬q∣b ∧ ∀ e∈E,e≠q := by
    obtain ⟨pr,low,_⟩ := mem_band.mp hq
    exact ⟨pr,fun d => (Nat.le_of_dvd bp d).not_gt (Nat.cast_lt.mp (bz.trans low)),fun e he => (Nat.cast_lt.mp (((es he).2.1.trans_lt gy').trans low)).ne⟩
  have last (m : ℕ) (k : ℤ) (_ : m∈Nat.factoredNumbers E) (ku : ∀ q∈E,¬q∣m → ¬q∣k.natAbs)
      (h : IsUnit (k:ZMod (modulus b))) : LastCap N L (1/100) D E m b c k h := by
    intro l u l0 lu ux; exact headcap l u b m c k E h l0 lu ux bp den (intercept_coprime hit) (fun _ hq => es hq) ku
  have subG : G⊆S := filter_subset ..
  have inside : S⊆Icc left right := indices_subset hp.pos
  have fit : p≤x^2 := Nat.cast_le.mp (upper.trans (rpow_le_self_of_one_le big.le (by norm_num : w₀≤1)))
  have ord : left≤right := lo_le_hi a hp.pos fit
  have diam : ((right:ℝ)-left)<H := by simpa [right,left,H,N] using span_lt (x:=x) a hp.pos
  let vl : ℝ := b*left+(c:ℝ); let vr : ℝ := b*right+(c:ℝ)
  have vbounds (i) (h : i∈S) : vl≤(valAt b c i:ℝ) ∧ (valAt b c i:ℝ)≤vr := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp (inside h); dsimp [vl,vr,valAt]; push_cast; constructor <;> gcongr
  have vsize (i) (h : i∈S) : ((valAt b c i).natAbs:ℝ)≤X := value_height hp hit (inside h) np den height
  let m := fun i => smallPart E (valAt b c i).natAbs
  have choose (i) (h : i∈G) : ∃ t s : ℕ, (t=1 ∨ t∈P) ∧ s.Prime ∧ (if t=1 then Z else z) ≤ s ∧ (m i*t)*s=(valAt b c i).natAbs := by
    obtain ⟨ii,nw,mu,nd⟩ := mem_filter.mp h
    exact choose_factors yp zp full hit hp zx zowner ii big rfl rfl r.cube r.pairTop
      (lt_of_not_ge nw) (vsize _ ii) (le_of_not_gt mu) (fun q hq dv => nd ⟨q,hq,dv⟩)
  choose! t s factor using choose
  have vord : vl≤vr := by dsimp only [vl,vr]; gcongr
  have width : vr-vl ≤ b*H := by dsimp only [vl,vr]; linarith only [mul_le_mul_of_nonneg_left diam.le (Nat.cast_nonneg (α:=ℝ) b)]
  have good := sum_residual (m:=m) (s:=s) (t:=t) (P:=P) (Z:=Z) (z:=z) (U:=U) read bp lp
    (by norm_num : (0:ℝ)≤1/100) (show 0≤X by dsimp only [X]; positivity) r.swTop gp.le width vord
    (rpow_le_rpow_of_exponent_le big.le (by norm_num : (1/5:ℝ)≤1/2)) (one_lt_rpow big (by norm_num))
    (rpow_le_rpow_of_exponent_le big.le (by norm_num : (1/5:ℝ)≤u₀)) (one_lt_rpow big (by norm_num)) u1 bank last
    (fun i h => ⟨small_support E _,le_of_not_gt (mem_filter.mp h).2.2.1,(factor i h).1,(factor i h).2.1,(factor i h).2.2.1,(factor i h).2.2.2,vsize _ (subG h),vbounds _ (subG h)⟩)
  let nrow := ⌈H⌉₊
  have subI : S⊆Ico left (left+nrow) := by
    have d : right-left<(nrow:ℤ) := by exact_mod_cast ((by push_cast; exact diam : ((right-left:ℤ):ℝ)<H).trans_le (Nat.le_ceil H))
    intro i h; obtain ⟨l,u⟩ := mem_Icc.mp (inside h); exact mem_Ico.mpr ⟨l,by omega⟩
  have small := smooth S E b nrow left c H subI ((Nat.ceil_lt_add_one gp.le).le.trans (by linarith only [h1]))
    ((rpow_le_rpow_of_exponent_le big.le (by norm_num : (1/200:ℝ)≤52/100)).trans r.Hlow)
    (fun q hq => ⟨(es hq).1,(es hq).2.1,(es hq).2.2.1⟩)
  have trial := defect_bill full hp lower r loss c
  have tiny := (small_values (S:=S) bp c (rpow_nonneg np.le (505/1000:ℝ))).trans r.smallCost
  have ledger := kept_bill S E F b c W U
  have count : (S.card:ℝ) = (sites x n a p).card := (card_indices ..).trans (card_sites ..).symm
  change ((sites x n a p).card:ℝ)<(3/2)*H/log H
  rw [←count]
  apply budget_upper r rfl logbig (show 0≤recip P by exact sum_nonneg fun _ _ => by positivity) pair
  let raw := (1+1/100:ℝ)*H*(1/log Z+recip P/log z)+2*X/L^D*(1+log U)*(1+recip P)
  change (S.card:ℝ) ≤ 4*H/L^2+8*H/(L/50)*tolerance+520*H/(L/50)^2+raw
  change ((kept S E F b c W U).card:ℝ) ≤ raw at good
  change ((S.filter fun i => ((valAt b c i).natAbs:ℝ)≤W).card:ℝ) ≤ H/L^2 at tiny
  change ((S.filter fun i => U<(smallPart E (valAt b c i).natAbs:ℝ)).card:ℝ) ≤ 3*H/L^2 at small
  change ((S.filter fun i => ∃ q∈F,q∣(valAt b c i).natAbs).card:ℝ) ≤ 8*H/(L/50)*tolerance+520*H/(L/50)^2 at trial
  exact ledger.trans ((add_le_add (add_le_add (add_le_add good tiny) small) trial).trans_eq (by ring))

/-- Uniform before the translate, installed modulus, focus, and individual owner.
The tolerance `1/100000` is independent of *both* height and head log powers. -/
theorem not_sharp_of_distribution (sw : SW) (J C : ℕ) (K : ℝ) : ∀ᶠ x : ℕ in atTop,
    ∀ (n : ℕ) (a : ℤ) (f : ℚ) (p : ℕ), Nat.primesLE x⊆n.primeFactors →
    (area x)^v₀ ≤ (p:ℝ) → (p:ℝ) ≤ (area x)^w₀ → Matches f p (-(a:ZMod p)) →
    (f.den:ℝ)≤(logs x)^J → 1+|(f:ℝ)|/area x≤(logs x)^J →
    mismatch a f ((logs x)^C) ((area x)^u₀)≤tolerance → ¬SharpRow x n a K p := by
  filter_upwards [private_upper_of_distribution sw J C, square_tendsto.eventually (eventually_room J K)] with x cap bound
  intro n a f p full plo phi hit den height loss rich
  let H := area x/p; let L := logs x
  have up := cap n a f p rich.1 full plo phi hit den height loss
  have r := bound p plo phi
  have np := zero_lt_one.trans r.big; have lp : 0<L := log_pos r.big
  have hp : 0<H := (rpow_pos_of_pos np _).trans_le r.Hlow
  have low := log_le_log (rpow_pos_of_pos np _) r.Hlow
  rw [log_rpow np] at low
  change 52/100*L≤log H at low
  have logpos : 0<log H := by linarith only [lp,low]
  have kl : K*log L≤L/10 := r.richLoss
  apply up.not_ge; apply le_trans _ rich.2
  change (3/2:ℝ)*H/log H ≤ 2*H/log H-K*log L*H/(log H)^2
  field_simp; linarith only [low,kl,lp]

/-- Turnkey version with the conventional (π minus Li/φ) endpoint estimate. -/
theorem not_sharp_of_SW (sw : SiegelWalfisz) (J C : ℕ) (K : ℝ) : ∀ᶠ x : ℕ in atTop,
    ∀ (n : ℕ) (a : ℤ) (f : ℚ) (p : ℕ), Nat.primesLE x⊆n.primeFactors →
    (area x)^v₀ ≤ (p:ℝ) → (p:ℝ) ≤ (area x)^w₀ → Matches f p (-(a:ZMod p)) →
    (f.den:ℝ)≤(logs x)^J → 1+|(f:ℝ)|/area x≤(logs x)^J →
    mismatch a f ((logs x)^C) ((area x)^u₀)≤tolerance → ¬SharpRow x n a K p :=
  not_sharp_of_distribution (sw_of_endpoints sw) J C K

end
end Erdos970.Research.Affine128
