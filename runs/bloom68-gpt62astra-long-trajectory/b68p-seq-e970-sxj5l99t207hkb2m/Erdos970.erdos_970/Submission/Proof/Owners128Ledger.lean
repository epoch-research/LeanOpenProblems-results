import Submission.Proof.Owners128Core

/-! # Pricing a missed secondary-precision test

The two-sided private ledger measures a *relative* loss. Use a relative
threshold proportional to `log log N / log N` before summing over labels;
a fixed relative threshold would not recover the secondary error. -/
namespace Erdos970.Research.Owners128
open Finset Real Filter Supply126 Brun.Edge Brun.Edge.Buffer.Joint
open Brun.Edge.Buffer.Joint.PrivateIndices27
open scoped Topology
noncomputable section

/-- At square scale, failing a `2B` secondary test implies the poor-label
inequality for relative threshold `B ℓ/L`. The positive secondary term of
the upper cap is used only with a nonnegative coefficient. -/
private theorem poor_label {x n p : ℕ} {a : ℤ} {B : ℝ} (hB : 0 ≤ B)
    (hN : 1 < ((x^2:ℕ):ℝ)) (hℓ : 0 ≤ log (log ((x^2:ℕ):ℝ)))
    (small : B*log (log ((x^2:ℕ):ℝ)) ≤ log ((x^2:ℕ):ℝ))
    (hp : p ∈ middle x) (bad : ¬ SharpRow x n a (2*B) p) :
    oneRow x n a p ≤ (1-B*log (log ((x^2:ℕ):ℝ))/log ((x^2:ℕ):ℝ))*cap ((x:ℝ)^2) p := by
  let N := ((x^2:ℕ):ℝ); let L := log N; let ℓ := log L; let t := N/p
  have np : 0<N := zero_lt_one.trans hN
  have lp : 0<L := log_pos hN
  have hcast : (x:ℝ)^2=N := (Nat.cast_pow x 2).symm
  obtain ⟨pr,_,up⟩ := mem_edgeChildren.mp hp
  rw [hcast] at up
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr pr.pos
  have t1 : 1<t := (one_lt_div pp).mpr (up.trans_lt ((rpow_lt_rpow_of_exponent_lt hN (by norm_num : (1:ℝ)/2<1)).trans_eq (rpow_one N)))
  have tpos := zero_lt_one.trans t1
  have tl : t≤N := div_le_self np.le (Nat.one_le_cast.mpr pr.pos)
  have ltpos := log_pos t1
  have bu : B*ℓ*log t ≤ B*ℓ*L := mul_le_mul_of_nonneg_left (log_le_log tpos tl) (mul_nonneg hB hℓ)
  have rel : 0≤1-B*ℓ/L := sub_nonneg.mpr ((div_le_one lp).mpr small)
  have price : B*ℓ/L*(2*t/log t) ≤ 2*B*ℓ*t/(log t)^2 := by
    field_simp [lp.ne',ltpos.ne',sq_pos_of_pos ltpos]
    exact bu
  have fail : ¬(2*t/log t-2*B*ℓ*t/(log t)^2 ≤ ((sites x n a p).card:ℝ)) := fun h => bad ⟨pr,h⟩
  have hrow : oneRow x n a p ≤ 2*t/log t-2*B*ℓ*t/(log t)^2 := by rw [← card_sites]; exact (lt_of_not_ge fail).le
  rw [hcast]; change oneRow x n a p ≤ (1-B*ℓ/L)*(2*(t/log t)+256*(t/(log t)^2))
  have nonneg : 0 ≤ (1-B*ℓ/L)*(256*(t/(log t)^2)) := mul_nonneg rel (by positivity)
  calc _ ≤ _ := hrow
       _ ≤ 2*t/log t-B*ℓ/L*(2*t/log t) := sub_le_sub_left price _
       _ = (1-B*ℓ/L)*(2*(t/log t)) := by ring
       _ ≤ _ := by rw [mul_add]; exact le_add_of_nonneg_right nonneg

/-- The secondary test discards at most a prescribed reciprocal mass, on
*every* full cover beyond one threshold. -/
theorem poor_mass {v w ξ : ℝ} (hv : (1:ℝ)/3 < v) (hw : w ≤ 1/2) (hξ : 0<ξ) :
    ∃ K > (0:ℝ), ∀ᶠ x : ℕ in atTop, let N := ((x^2:ℕ):ℝ)
      ∀ (n : ℕ) (a : ℤ), Full x n a → ∀ S ⊆ band N v w,
        (∀ p ∈ S, ¬ SharpRow x n a K p) → recip S ≤ ξ := by
  obtain ⟨C,ledger⟩ := covered_thin_private
  let B := 16/ξ
  have bp : 0<B := div_pos (by norm_num) hξ
  have bξ : B*ξ=16 := div_mul_cancel₀ _ hξ.ne'
  have loggrow := tendsto_log_atTop.comp square_tendsto
  have small := isLittleO_log_id_atTop.bound (inv_pos.mpr bp)
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [ledger, (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1:ℝ),
    (tendsto_log_atTop.comp loggrow).eventually_ge_atTop (max 1 C),loggrow.eventually small,
    square_tendsto.eventually_gt_atTop 1] with x bill lx ell sm big
  dsimp only; intro n a full S sub poor
  let N := ((x^2:ℕ):ℝ); let L := log N; let ℓ := log L
  have hlog : L=2*log (x:ℝ) := by simp [L,N,log_pow]
  have lp : 0<L := log_pos big
  have e1 : 1≤ℓ := (le_max_left ..).trans ell
  have ep : 0<ℓ := zero_lt_one.trans_le e1
  have ce : C≤ℓ := (le_max_right ..).trans ell
  change 1≤log (x:ℝ) at lx
  change ‖ℓ‖ ≤ B⁻¹ * ‖L‖ at sm
  have sm' : ℓ ≤ B⁻¹*L := by simpa only [id_eq,Real.norm_of_nonneg ep.le,Real.norm_of_nonneg lp.le] using sm
  have cut : B*ℓ≤L := by simpa only [←mul_assoc,mul_inv_cancel₀ bp.ne',one_mul] using mul_le_mul_of_nonneg_left sm' bp.le
  have mid : S ⊆ middle x := by
    intro p hp; obtain ⟨pr,lo,hi⟩ := mem_band.mp (sub hp)
    apply mem_edgeChildren.mpr; rw [← Nat.cast_pow]; exact ⟨pr,(rpow_le_rpow_of_exponent_le big.le hv.le).trans_lt lo,
      hi.trans (rpow_le_rpow_of_exponent_le big.le hw)⟩
  have used := bill (D:=1) (k:=x) (by decide) (by simp) (by simpa using lx) full.pos full.cost a full.covered
    (ε:=B*ℓ/L) (by positivity) S mid (fun p hp => poor_label bp.le big ep.le cut (mid hp) (poor p hp))
  have lg : log (log (x:ℝ)) ≤ ℓ := log_le_log (zero_lt_one.trans_le lx) (by linarith only [hlog,lx])
  have loss : 3/16*B*ℓ*recip S ≤ 2*ℓ := by
    simp only [Nat.cast_one,log_one,sub_zero] at used
    have id : 3/8*(B*ℓ/L)*log (x:ℝ)=3/16*B*ℓ := by
      rw [show log (x:ℝ)=L/2 by linarith only [hlog]]; field_simp; ring
    rw [id] at used
    exact used.trans (by linarith only [lg,ce])
  by_contra! h
  have more := mul_lt_mul_of_pos_left h (show 0<3/16*B*ℓ by positivity)
  nlinarith only [more,loss,show 3/16*B*ℓ*ξ=3*ℓ by rw [show 3/16*B*ℓ*ξ=3/16*(B*ξ)*ℓ by ring,bξ]; ring,ep]

end
end Erdos970.Research.Owners128
