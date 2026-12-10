import Submission.BadMassPool
import Submission.BadMassBudget

/-! # Paid rare mean of the actual nonloop, nonregular near edges

A single tier-only denominator suffices, uniformly in the target, the common
factor, and both orientations. The final degree need not be a function of a
single stage: a cap by the maximum over a 34-stage lookahead is enough. -/
noncomputable section
namespace Erdos66.Assembly.Design
open Finset Filter Topology NearMean Schedule
variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)
variable (hE : ∀ k, pay rareNeed k ≤ E k) (hr : ∀ k, pay rareNeed k ≤ r k)

include hE hr in
/-- The unscaled estimate on the genuine target block: `log n` divided by
`(k+1) * exp(100*16^(3*(k+4)^2+8))`, `k = k(occ 32 n)`. -/
theorem rareMass_le_target : ∀ᶠ n : ℕ in atTop, let k := W.S.k (W.S.occ 32 n)
    W.rareMass n ≤ Real.log n / (((k:ℝ)+1)*Real.exp (rareExponent k)) := by
  have paid := W.cyclicBadFirst_paid_le (fun k ↦ (pay_rawNeed_le_rareNeed k).trans (hE k))
    (fun k ↦ (pay_rawNeed_le_rareNeed k).trans (hr k))
  filter_upwards [W.rareMass_le_of_cyclic,eventually_near_window W.aligned (by decide),
    eventually_on_pairs W.aligned (by decide) paid,(W.S.tendsto_occ 32).eventually W.eventually_rare_width]
    with n hn hwin hc hw
  let j := W.S.occ 32 n; let k := W.S.k j
  apply le_trans _ (rare_budget_cancels (k := k) (m := W.S.W.m j)
    ((Nat.le_add_right ..).trans (rareSpan_ge (by omega : k ≤ k+4) hw)) (Real.log_natCast_nonneg n))
  apply hn _ (by positivity); intro p hp f hf
  have hst := (mem_nearPairs.mp hp).1
  obtain ⟨hs,ht⟩ := W.mem_commonFactors.mp hf
  have hidx := (hwin p hp).1
  have hbf : W.S.W.b p.1+1 ≤ f := hs.1
  have hkj : k ≤ W.S.k f+1 := W.S.W.adjacent (j := p.1) (by omega) (by dsimp only [j]; omega)
  have htF := (W.tol_budget rareNeed (by omega : k ≤ W.S.k f+4) (hE _) (hr _)).2
  have hε := mul_le_mul_of_nonneg_left htF (by norm_num : (0:ℝ) ≤ 4)
  exact ⟨(hc p hp p.1 p.2 n f rfl hst hs ht).trans hε,
    (hc p hp p.2 p.1 n f (max_comm ..) ⟨hst.2,hst.1⟩ ht hs).trans hε⟩

/-- Transfer any eventual target estimate uniformly to *all* targets on or
after a sufficiently late block (not just a sequence of chosen representatives). -/
lemma eventually_above_rareBlock {Q : ℕ → Prop} (h : ∀ᶠ n in atTop, Q n) :
    ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, j ≤ W.S.occ 32 n → Q n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop (W.S.occ 32 N)] with j hj n hn
  exact hN n (le_of_not_ge fun hle ↦ hj.not_ge (hn.trans (W.S.occ_mono 32 hle)))

include hE hr in
theorem rareMass_le_block : ∀ᶠ j : ℕ in atTop, ∀ n, W.S.occ 32 n=j →
    W.rareMass n ≤ Real.log n / (((W.S.k j:ℝ)+1)*Real.exp (rareExponent (W.S.k j))) := by
  filter_upwards [W.eventually_above_rareBlock (W.rareMass_le_target hE hr)] with j h n hn
  exact hn ▸ h n hn.ge

include hE hr in
/-- Uniformly in the degree, *after* the exponential amplification, the
remaining loss is only `1/(k+1)` on the normalized log scale. -/
theorem scaled_rareMass_le : ∀ᶠ n : ℕ in atTop, let k := W.S.k (W.S.occ 32 n)
    ∀ D : ℕ, D ≤ rareDegree k → Real.exp ((2*D+1:ℕ):ℝ)*W.rareMass n ≤ Real.log n / ((k:ℝ)+1) := by
  filter_upwards [W.rareMass_le_target hE hr] with n h k D hD
  apply (mul_le_mul (Real.exp_le_exp.mpr (Nat.cast_le.mpr (colors_le_rareExponent hD))) h
    (W.rareMass_nonneg n) (Real.exp_nonneg _)).trans_eq
  change Real.exp (rareExponent k)*(Real.log n / (((k:ℝ)+1)*Real.exp (rareExponent k))) = _
  field_simp

include hE hr in
/-- Degree may depend on the target and on the entire finite neighborhood. -/
theorem tendsto_scaled_rareMass_of_cap (D : ℕ → ℕ)
    (hD : ∀ᶠ n : ℕ in atTop, D n ≤ rareDegree (W.S.k (W.S.occ 32 n))) :
    Tendsto (fun n : ℕ ↦ Real.exp ((2*D n+1:ℕ):ℝ)*W.rareMass n / Real.log n) atTop (𝓝 0) := by
  let k n := W.S.k (W.S.occ 32 n)
  have hk : Tendsto (fun n : ℕ ↦ (k n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp (W.S.W.divergent.comp (W.S.tendsto_occ 32)))
  apply squeeze_zero' (.of_forall fun n ↦ div_nonneg (mul_nonneg (Real.exp_nonneg _) (W.rareMass_nonneg n))
    (Real.log_natCast_nonneg n)) _ (hk.const_div_atTop 1)
  filter_upwards [W.scaled_rareMass_le hE hr,hD,eventually_ge_atTop 2] with n h hd hn
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  calc _ ≤ (Real.log n / ((k n:ℝ)+1)) / Real.log n := div_le_div_of_nonneg_right (h _ hd) hl.le
       _ = _ := by field_simp

include hE hr in
theorem tendsto_scaled_rareMass (D : ℕ → ℕ)
    (hD : ∀ᶠ n : ℕ in atTop, D n ≤ 32*4^(W.S.W.m (W.S.occ 32 n)+4)) :
    Tendsto (fun n : ℕ ↦ Real.exp ((2*D n+1:ℕ):ℝ)*W.rareMass n / Real.log n) atTop (𝓝 0) := by
  apply W.tendsto_scaled_rareMass_of_cap hE hr D
  filter_upwards [hD,(W.S.tendsto_occ 32).eventually W.eventually_degree_covered] with n hd h
  exact hd.trans (h _ (Nat.le_add_right ..))

end Erdos66.Assembly.Design
