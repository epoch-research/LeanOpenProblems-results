import Submission.Proof.Owners128Physical
import Submission.Proof.Owners128Scales

/-! # Uniform restricted extraction on the full official square

The selectable target set is exactly `Q`; the exclusion set is the whole
`fullBank`. All owners use the *same* family at `sqrt (N/P)`. -/
namespace Erdos970.Research.Owners128
open Finset Real Filter Supply126 Surplus127 Group127
open scoped Topology
noncomputable section

/-- Construct the restricted family and all owner-side inputs of `rich_focus`
from the actual site counts. Neither a density nor a prime-in-dyad estimate
is needed here. -/
theorem restricted_family {A M α B v w K ε : ℝ} {r : ℕ} (ha : 0<A) (hm : 0<M)
    (hα : 0<α) (hB : 40*(r:ℝ)≤log B) (bp : 0<B) (rp : 0<r) (sep : α*B≤M)
    (hv : (1:ℝ)/3<v) (hw : w<1/2) (amp : K+12≤ε*A/512) :
    ∀ᶠ x : ℕ in atTop, let N := x^2; let L := log N
      ∀ (n : ℕ) (a : ℤ), Full x n a → ∀ (P : ℕ) (O Q : Finset ℕ),
        (N:ℝ)^v ≤ P → (P:ℝ) ≤ (N:ℝ)^w →
        (∀ p ∈ O, P≤p ∧ p<2*P ∧ SharpRow x n a K p) → Q ⊆ fullBank L M (2*M) → ε ≤ recip Q →
        ∃ F : Family, F.r=r ∧ F.X=sqrt ((N:ℝ)/P) ∧ F.W=L^A ∧ F.Z=⌊F.X/L^10⌋₊ ∧
          F.Q=Q ∧ F.S=fullBank L α (α*B) ∧ F.D=∅ ∧ F.T=fullBank L M (2*M) ∧
          (∀ q ∈ Q, q ∈ n.primeFactors) ∧
          ∀ p ∈ O, p.Prime ∧ F.cap<p ∧ P≤p ∧ p<2*P ∧ 2*⌊F.W^4⌋₊<p ∧
            Rich F N p L K (fun s => -(a:ZMod s)) := by
  have vp : 0<v := by linarith only [hv]
  obtain ⟨C,_,supply⟩ := extraction (x:=(1-w)/2) (u:=0) ha hm hα hB bp rp sep le_rfl (by linarith only [hw])
  filter_upwards [square_tendsto.eventually supply,square_tendsto.eventually (row_margins ha amp C),
    square_tendsto.eventually (below_owner A hv hw.le),square_tendsto.eventually (log_power_gap (4*A) vp),
    square_tendsto.eventually (log_power_gap (2*M) (by norm_num : (0:ℝ)<1/2)),
    (tendsto_log_atTop.comp square_tendsto).eventually_ge_atTop 1,square_tendsto.eventually_gt_atTop 1] with x ext margins below modes targets hl big
  dsimp only; intro n a full P O Q lo hi owners qt qm
  let N := x^2; let L := log N; let ℓ := log L
  let H := (N:ℝ)/P; let X := sqrt H; let W := L^A; let Z := ⌊X/L^10⌋₊
  let T := fullBank L M (2*M); let S := fullBank L α (α*B)
  change 1≤L at hl; change 1<(N:ℝ) at big
  have lp := zero_lt_one.trans_le hl
  have ep : 0≤ℓ := log_nonneg hl
  have pp := Nat.cast_pos.mp ((rpow_pos_of_pos (zero_lt_one.trans big) v).trans_le lo)
  have hX : (N:ℝ)^((1-w)/2) ≤ X := (owner_scale big.le lo hi).1
  have hW : 1≤W := one_le_rpow hl ha.le
  have hZ : (Z:ℝ)≤X := (Nat.floor_le (show 0≤X/L^10 by dsimp [X]; positivity)).trans
    (div_le_self (sqrt_nonneg _) (one_le_pow₀ hl))
  let bk : Banks T ∅ S Q {1} := physical_banks hl sep (by simp) hm.le Subset.rfl qt (Or.inl rfl)
  let F : Family := ⟨T,∅,S,Q,{1},r,Z,X,W,bk,hZ,hW⟩
  have gain := ext H ∅ S Q {1} hX (by simp) Subset.rfl qt (Or.inl rfl) (by simp)
    (Or.inr (by change recip (S \ S) ≤ _; simp [recip])) (by norm_num [recip])
  change log H/2-10*ℓ+recip Q*recip {1}*(A*ℓ/512) ≤ phiMass F.J ∧ phiMass F.J ≤ log H/2+A*ℓ+C at gain
  have low : log H/2-10*ℓ+ε*A*ℓ/512 ≤ phiMass F.J := by
    have coeff := mul_le_mul_of_nonneg_right qm (show 0≤A*ℓ/512 by positivity)
    have aux : recip ({1}:Finset ℕ)=1 := by norm_num [recip]
    rw [aux,mul_one] at gain; linarith only [gain.1,coeff]
  have sq : sqrt (N:ℝ)=(x:ℝ) := by simp [N,sqrt_sq]
  obtain ⟨bo,bx⟩ := below P lo hi
  change 2*X*W < (P:ℝ) at bo; change 2*X*W < sqrt (N:ℝ) at bx
  have capr : (F.cap:ℝ)≤2*X*W := Nat.floor_le (show 0≤2*X*W by dsimp [X,W]; positivity)
  have capx := Nat.cast_le.mp ((capr.trans bx.le).trans_eq sq)
  have capp := Nat.cast_lt.mp (capr.trans_lt bo)
  have pm : (P:ℝ) ≤ sqrt (N:ℝ) := hi.trans (by rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le big.le hw.le)
  change 2*L^(4*A) < (N:ℝ)^v at modes
  have weq : W^4=L^(4*A) := by
    rw [←rpow_natCast W 4,show W=L^A by rfl,←rpow_mul lp.le]; congr 1; push_cast; ring
  have mode : 2*⌊F.W^4⌋₊ < P := by
    have fr : ((⌊F.W^4⌋₊:ℕ):ℝ) ≤ L^(4*A) := (Nat.floor_le (pow_nonneg (zero_le_one.trans hW) 4)).trans_eq weq
    exact_mod_cast (show 2*((⌊F.W^4⌋₊:ℕ):ℝ)<P from (mul_le_mul_of_nonneg_left fr zero_le_two).trans_lt (modes.trans_le lo))
  refine ⟨F,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro q hq
    obtain ⟨pr,_,up⟩ := mem_band.mp (mem_filter.mp (qt hq)).1
    change 2*L^(2*M)<(N:ℝ)^(1/2:ℝ) at targets
    rw [←sqrt_eq_rpow,sq] at targets
    have nn := rpow_nonneg lp.le (2*M)
    exact full.installed (Nat.mem_primesLE.mpr ⟨Nat.cast_le.mp (by linarith only [up,targets,nn] : (q:ℝ)≤x),pr⟩)
  · intro p hp; obtain ⟨p₁,p₂,row⟩ := owners p hp
    obtain ⟨t1,lower,upper,taper⟩ := margins P p (phiMass F.J) pp p₁ p₂ pm low gain.2
    refine ⟨row.1,capp.trans_le p₁,p₁,p₂,mode.trans_le p₁,t1,lower,upper,taper,?_⟩
    exact official_sites full row F capx (capp.trans_le p₁)

end
end Erdos970.Research.Owners128
