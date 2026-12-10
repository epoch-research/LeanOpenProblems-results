import Submission.E66ProfilePolicy
import Submission.E66CohortUse

/-! # Uniform clock allowances on the actual near-era menu

The dyad top need not be in a represented era: a witness for that era may
be as low as `nearStart k`. Its log-distance from the top costs the near
depth, separately from its own macro age. All bounds use the factory clock
as given, including when its precision levels have been slowed further. -/
set_option autoImplicit false
noncomputable section
namespace E66DeckClock
open E66Cohort E66ProfilePhysical E66Time Finset Filter
variable {req : Requests} (F : Factory req)

private theorem depth_allowance (m : ℕ) (hm : 0 < m) :
    ∀ᶠ k : ℕ in atTop, depth k ≤ k/m := by
  have hlog : Tendsto Nat.log2 atTop atTop := tendsto_atTop.mpr fun i =>
    (eventually_ge_atTop (2^i)).mono fun n hn =>
      (Nat.le_log2 ((pow_pos (by decide) i).trans_le hn).ne').mpr hn
  have poly : PolyBound (fun r : ℕ => m*(r+1)^3) := ⟨m,3,fun _ => le_rfl⟩
  filter_upwards [hlog.eventually (poly.eventually_lt_pow_div (by decide : 0 < 1)),
    eventually_gt_atTop (0:ℕ)] with k hk hpos
  apply (Nat.le_div_iff_mul_le hm).mpr
  exact (by simpa only [depth,Nat.div_one,Nat.mul_comm _ m] using hk.le :
    depth k*m ≤ 2^k.log2).trans (Nat.log2_self_le hpos.ne')

/-- At a site's *own* physical round, arbitrary constant multiples of the
width and tag bits fit the log scale. The age bound is the integer estimate
underlying `age_log_proportion`. -/
private theorem site_clock (m : ℕ) : ∀ᶠ x : ℕ in atTop,
    let r := F.schedule.roundOf (F.time.era x)
    m*F.width r ≤ x.log2 ∧ m*F.tag r ≤ x.log2 ∧ (F.time.age x).log2 ≤ 5*F.width r := by
  have grow : Tendsto (pieces F.level) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp F.level_grows
  have poly : PolyBound (fun r : ℕ => m * F.tag r) :=
    ⟨m,1,fun r => by simpa only [pow_one] using Nat.mul_le_mul_left m ((F.tag.le_round r).trans r.le_succ)⟩
  filter_upwards [F.time_geometry.eventually_scale F.level_le F.shape_poly F.count_poly F.spacing_poly,
    F.round_sites.eventually (grow.eventually_ge_atTop m),
    F.round_sites.eventually (poly.eventually_lt_pow_div (by decide : 0 < 1))] with x hs hp ht
  let r := F.schedule.roundOf (F.time.era x)
  have hscale : 2*2^r ≤ x.log2 := by simpa only [r,F.round_eq] using hs.1
  have hpow : 2^r ≤ x.log2 := by omega
  exact ⟨((Nat.mul_le_mul_right (F.width r) hp).trans_eq (pieces_mul_width F.level_le r)).trans hpow,
    (by simpa only [Nat.div_one] using ht.le : m*F.tag r ≤ 2^r).trans hpow,
    by
      change (F.time.age x).log2 ≤ 5 * width F.level (F.schedule.roundOf (F.time.era x))
      rw [F.round_eq]; exact hs.2.2.le⟩

private theorem widthAt_le_twice (s : ℕ) :
    widthAt F s ≤ 2*F.width (F.schedule.roundOf s) := by
  let r := F.schedule.roundOf s
  change max (F.schedule.w r) (F.schedule.w (r+1)) ≤ 2*F.schedule.w r
  apply max_le (by omega)
  rcases F.schedule.step r with h|h
  · exact (F.schedule.fixed_axes h).2.le
  · rw [(F.schedule.rising_axes h).2]; omega

/-- `u = k/m` can be an arbitrarily small fraction of the dyad label.
The same threshold works for every policy and every era actually present,
including the early era in a two-era dyad. The `+2` in the exponent pays
both the dyad's upper endpoint and the inclusive macro count. -/
theorem era_allowance (m : ℕ) (hm : 0 < m) : ∀ᶠ k : ℕ in atTop,
    ∀ (z : Policy) s, s ∈ eras (F.physical z) k → let u := k/m
      (s = F.time.era (nearStart k) ∨ s = F.time.era (nearStart k)+1) ∧
      k+2-2*(F.schedule.layout s).half ≤ 7*u ∧
      widthAt F s ≤ 2*u ∧ F.tag (F.schedule.roundOf s) ≤ u := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (site_clock F m)
  filter_upwards [nearStart_tendsto.eventually_ge_atTop N, depth_allowance m hm,
    (Nat.tendsto_div_const_atTop hm.ne').eventually_ge_atTop 2,
    F.near_dyads ({} : Policy)] with k hk hd hu hnear z s hs
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨hx₀,hx₁⟩ := mem_Ico.mp hx
  let s := F.time.era x
  let r := F.schedule.roundOf s
  have hxpos : x ≠ 0 := ((pow_pos (by decide : 0 < 2) _).trans_le hx₀).ne'
  have hlo : k-depth k ≤ x.log2 := (Nat.le_log2 hxpos).mpr hx₀
  have hhi : x.log2 ≤ k := Nat.le_of_lt_succ ((Nat.log2_lt hxpos).mpr hx₁)
  obtain ⟨hw,ht,ha⟩ := hN x (hk.trans hx₀)
  have hw' : F.width r ≤ k/m := (Nat.le_div_iff_mul_le hm).mpr
    ((Nat.mul_comm ..).le.trans (hw.trans hhi))
  have ht' : F.tag r ≤ k/m := (Nat.le_div_iff_mul_le hm).mpr
    ((Nat.mul_comm ..).le.trans (ht.trans hhi))
  refine ⟨(hnear x hx₀ hx₁).1,?_,(widthAt_le_twice F s).trans (Nat.mul_le_mul_left 2 hw'),ht'⟩
  rw [F.time.log2_age,← F.layout_half_eq] at ha
  change x.log2-2*(F.schedule.layout s).half ≤ 5*F.width r at ha
  change k+2-2*(F.schedule.layout s).half ≤ 7*(k/m)
  omega

end E66DeckClock
