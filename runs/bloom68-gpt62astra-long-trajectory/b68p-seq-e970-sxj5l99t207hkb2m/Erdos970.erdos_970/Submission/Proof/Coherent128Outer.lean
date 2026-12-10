import Submission.Proof.Coherent128Deletion
import Submission.Proof.Coherent128Inputs

/-! # Outer amplification: focus the rich misses against the old chart's hits -/
namespace Erdos970.Research.Coherent128
open Real Filter Finset Owners128 Focus127 Supply126 LinePack125
open scoped Classical Topology
noncomputable section

/-- A fixed large exponent suffices to identify even using only the common
targets, which need not have positive reciprocal mass in their dyad. -/
theorem target_many {M : ℝ} (hm : 4≤M) : ∀ᶠ z in large, ∀ Y : ℕ, z.L^M ≤ (Y:ℝ) → 12*z.L < sqrt Y := by
  filter_upwards [log_grows.eventually_gt_atTop 12] with z hl
  intro Y lb
  have lp : 1≤z.L := by linarith only [hl]
  have h : z.L^4≤(Y:ℝ) := (show z.L^4≤z.L^M by rw [←rpow_natCast]; exact rpow_le_rpow_of_exponent_le lp hm).trans lb
  have sq := sqrt_le_sqrt h
  rw [show z.L^4=(z.L^2)^2 by ring,sqrt_sq (sq_nonneg _)] at sq
  exact (by nlinarith only [mul_lt_mul_of_pos_right hl (by linarith only [hl] : 0<z.L)] : 12*z.L<z.L^2).trans_le sq

/-- Consequence B for every compact power band in `(1/3,1/2)`. The full
threshold precedes the actual square; the tolerance precedes the threshold. -/
theorem outer_deletion {K C v w ε : ℝ} (kp : 0≤K) (cp : 0≤C)
    (hv : (1:ℝ)/3<v) (vw : v<w) (hw : w<1/2) (ep : 0<ε) :
    ∀ᶠ z in large, ∀ f : ℚ, Seed K C z f → recip (bad z f (band z.N v w)) < ε := by
  have tenth : (0:ℝ)<1/10 := by norm_num
  obtain ⟨M₁,m₁,del⟩ := seed_deletion kp cp tenth
  obtain ⟨_,_,M₂,_,first⟩ := dense_at_prefix hv vw hw ep (by norm_num : (0:ℝ)<1/2)
  let M := max (max 4 M₁) M₂
  have h₁ : M₁≤M := (le_max_right ..).trans (le_max_left ..)
  have h₂ : M₂≤M := le_max_right ..
  have four : 4≤M := (le_max_left ..).trans (le_max_left ..)
  obtain ⟨D,dp,run⟩ := first M h₂
  have vp : 0<v := by linarith only [hv]
  filter_upwards [run,del M h₁,log_grows.eventually (target_bank (m₁.trans_le h₁)),
    target_many four,sparse_many dp.le vp,area_grows.eventually_ge_atTop 2] with z choose matchQ tb many manyE big
  intro f seed
  let S := bad z f (band z.N v w); let T := fullBank z.L M (2*M); let Q := good z f T
  by_contra! loss
  have qt : Q ⊆ T := filter_subset ..
  have qm : 1/2 ≤ recip Q := by
    have l : recip (T \ Q)<1/10 := matchQ f seed
    linarith only [reciprocal_split qt,tb.1,l]
  obtain ⟨P,O,lo,_,os,_,g,Y,E,U,bg,sub,count,hit,yl,uq,high,onU,_⟩ := choose S Q sdiff_subset loss qt qm
  have eqn := identify big seed.1 bg z.digit ((many Y yl).trans high) (fun q hq => ⟨(onU q hq).1,(mem_filter.mp (uq hq)).2,(onU q hq).2.2⟩)
  have nn := (show 0≤12*z.L by exact mul_nonneg (by norm_num) (log_nonneg (by linarith only [big])))
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp (nn.trans_lt ((manyE P lo).trans_le count)))
  exact (mem_bad.mp (os (sub hp))).2 (eqn ▸ hit p hp)

/-- The sparse support used to identify charts is now replaced by a
*dense* dyad of matches. `K',d` are independent of future reruns. -/
theorem dense_matches {K C : ℝ} (kp : 0≤K) (cp : 0≤C) : ∃ K' > (0:ℝ), ∃ d > (0:ℝ),
    ∀ᶠ z in large, ∀ f : ℚ, Seed K C z f → ∃ P O, Cohort z f K' d P O := by
  obtain ⟨ηp,bandMass⟩ := band_supply (show 0<v₀ by norm_num [v₀]) (show v₀<w₀ by norm_num [v₀,w₀])
  have pos := half_pos ηp
  obtain ⟨K',k',d,dp,run⟩ := dense_owners (show (1:ℝ)/3<v₀ by norm_num [v₀]) (show v₀<w₀ by norm_num [v₀,w₀]) (show w₀<1/2 by norm_num [w₀]) pos
  refine ⟨K',k',d,dp,?_⟩
  filter_upwards [outer_deletion kp cp (show (1:ℝ)/3<v₀ by norm_num [v₀]) (show v₀<w₀ by norm_num [v₀,w₀]) (show w₀<1/2 by norm_num [w₀]) pos,
    side_grows.eventually bandMass,side_grows.eventually run] with z del mass owners
  intro f seed
  let B := band z.N v₀ w₀; let S := good z f B
  have sub : S ⊆ B := filter_subset ..
  have lost : recip (B \ S)<_ := del f seed
  change log (w₀/v₀)/2 ≤ recip B at mass
  have sm := show log (w₀/v₀)/2/2 ≤ recip S by linarith only [reciprocal_split sub,lost,mass]
  obtain ⟨P,O,dy,lo,hi,os,count,rich⟩ := owners z.n z.a z.full S sub sm
  refine ⟨P,O,dy,lo,hi,count,?_⟩; intro p hp
  obtain ⟨l,u,row⟩ := rich p hp; exact ⟨l,u,row,(mem_filter.mp (os hp)).2⟩

end
end Erdos970.Research.Coherent128
