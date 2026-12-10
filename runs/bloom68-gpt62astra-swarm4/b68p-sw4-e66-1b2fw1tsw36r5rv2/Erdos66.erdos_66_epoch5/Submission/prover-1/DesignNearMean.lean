import Submission.NormalizedCyclic

/-! # Paying for the normalized DP, and the design's ordered near mean -/

noncomputable section
namespace Erdos66.Assembly
open Finset Filter Topology Schedule NearMean Radix GuardedCell

/-- An eventual upper envelope on the span of two adjacent active windows. -/
def rawSpan (k : ℕ) : ℕ := 3*(k+2)^2+4
/-- Tier-only precision cost, independent of any chosen prime or of the target. -/
def rawNeed (k : ℕ) : ℕ := 100*(k+2)*(rawSpan k * 2^(rawSpan k)+1)
def rawTheta (k : ℕ) : ℝ := 1/((rawNeed k:ℝ)+1)

lemma rawTheta_nonneg (k : ℕ) : 0 ≤ rawTheta k := by unfold rawTheta; positivity
lemma rawTheta_le_one (k : ℕ) : rawTheta k ≤ 1 :=
  div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (rawNeed k)]) (by positivity)

private lemma raw_power_cost {k m : ℕ} (hm : m ≤ rawSpan k) :
    ((m:ℝ)*2^m)*rawTheta k ≤ 1/((k:ℝ)+2) := by
  have e := Nat.mul_le_mul hm (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
  have h : m*2^m*(k+2) ≤ rawNeed k+1 := calc
    _ ≤ (rawSpan k*2^(rawSpan k)+1)*(100*(k+2)) := Nat.mul_le_mul (by omega) (by omega)
    _ = rawNeed k := Nat.mul_comm ..
    _ ≤ _ := Nat.le_succ _
  have hn : (0:ℝ) < (rawNeed k:ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hk : (0:ℝ) < (k:ℝ)+2 := by positivity
  rw [rawTheta,mul_one_div,div_le_div_iff₀ hn hk,one_mul]
  exact_mod_cast h

private lemma power_error {x θ : ℝ} (h : |x-1| ≤ θ) (hx : |x| ≤ 2) (m : ℕ) :
    |x^m-1| ≤ ((m:ℝ)*2^m)*θ := by
  have H := abs_pow_sub_pow_le x 1 m
  rw [one_pow,abs_one] at H
  apply H.trans
  calc
    _ ≤ θ*(m:ℝ)*2^m := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) ?_ (by positivity) ?_
      · exact (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left ..)) (max_le hx (by norm_num)) _).trans
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le ..))
      · exact mul_nonneg ((abs_nonneg _).trans h) (Nat.cast_nonneg _)
    _ = _ := by ring

lemma raw_power_bounds {k m : ℕ} (hm : m ≤ rawSpan k) :
    1-1/((k:ℝ)+2) ≤ (1-rawTheta k)^m ∧ (1+rawTheta k)^m ≤ 1+1/((k:ℝ)+2) := by
  have h0 := rawTheta_nonneg k; have h1 := rawTheta_le_one k
  have L := abs_le.mp ((power_error (x := 1-rawTheta k) (by rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg h0])
    (abs_le.mpr ⟨by linarith,by linarith⟩) m).trans (raw_power_cost hm))
  have U := abs_le.mp ((power_error (x := 1+rawTheta k) (by rw [add_sub_cancel_left,abs_of_nonneg h0])
    (abs_le.mpr ⟨by linarith,by linarith⟩) m).trans (raw_power_cost hm))
  constructor <;> linarith only [L.1,U.2]

namespace Design
variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

/-- A pointwise bound on the inverse middle-width error, valid even during
startup. The log-ratio estimate applies at the *smaller* endpoint's bottom. -/
lemma midWidth_ge_succ {s t : ℕ} (hst : Adj s t) : max s t + 1 ≤ W.midWidth s t := by
  let j := max s t; let f := W.S.W.b (min s t)
  have hj : j ≤ 2*f+1 := by have := W.S.W.half (min s t); obtain ⟨hs,ht⟩ := hst; dsimp [j,f]; omega
  have hA : (64:ℝ) ≤ W.S.A := by exact_mod_cast W.S.offset_ge
  have hj' : (j:ℝ) ≤ 2*(f:ℝ)+1 := by exact_mod_cast hj
  have hq : (1:ℝ) ≤ (f:ℝ)+W.S.A := by linarith [Nat.cast_nonneg (α := ℝ) f]
  have hhalf := (W.S.tag_ratio_le hj).trans (show (8:ℝ)/((j:ℝ)+W.S.A) ≤ 1/2 by
    apply (div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])).2; linarith [Nat.cast_nonneg (α := ℝ) j])
  have hU := (div_le_iff₀ (W.S.L_pos f)).1 hhalf
  have hd : 2*(j:ℝ) ≤ W.S.L f := calc
    _ ≤ ((f:ℝ)+W.S.A)^2 := by nlinarith [sq_nonneg ((f:ℝ)+W.S.A-2)]
    _ ≤ ((f:ℝ)+W.S.A)^4 := pow_le_pow_right₀ hq (by decide)
    _ ≤ _ := W.S.large f
  have hu : 0 < W.S.U j := prod_pos fun f _ ↦ W.lay.hK f
  apply (Nat.le_div_iff_mul_le hu).2
  have hz : (0:ℝ) < (j:ℝ)+1 := by positivity
  have hl : Real.log (((j:ℝ)+1)*(W.S.U j)) ≤ W.S.L f := by
    rw [Real.log_mul hz.ne' (Nat.cast_ne_zero.mpr hu.ne')]; linarith [Real.log_le_sub_one_of_pos hz]
  exact_mod_cast (Real.log_le_log_iff (mul_pos hz (Nat.cast_pos.mpr hu)) (Nat.cast_pos.mpr (W.S.B_pos f))).1 hl

lemma eventually_rowLen : ∀ᶠ j in atTop, ∀ s t : ℕ, max s t=j → Adj s t → W.rowLen s t ≤ rawSpan (W.S.k j) := by
  filter_upwards [W.S.W.eventually_width] with j hj s t e hst
  have hm : W.S.W.m j ≤ 3*(W.S.k j)^2 := by
    have hm' : (W.S.W.m j:ℝ) ≤ 3*(W.S.k j:ℝ)^2 := hj.2.trans (by
      rw [sq,←mul_assoc]; gcongr; exact Real.log_le_self (Nat.cast_nonneg _))
    exact_mod_cast hm'
  have h := W.rowLen_le hst; rw [e] at h
  have := Nat.pow_le_pow_left (by omega : W.S.k j ≤ W.S.k j+2) 2
  unfold rawSpan; omega

/-- Any factor at or above the common lower cut is at most one tier behind
`max s t`. This works for arbitrary additional costs paid via `tol_budget`. -/
lemma window_tier {s t f : ℕ} (hst : Adj s t) (hl : W.rowLo s t ≤ f) : W.S.k (max s t) ≤ W.S.k f+1 := by
  obtain ⟨hs,ht⟩ := hst
  rw [W.rowLo_eq,Ladder.start] at hl
  exact W.S.W.adjacent (j := min s t) (by omega) (by omega)

variable (hE : ∀ k, pay rawNeed k ≤ E k) (hr : ∀ k, pay rawNeed k ≤ r k)

include hE hr in
lemma window_tol {s t : ℕ} (hst : Adj s t) (f : ℕ) (hl : W.rowLo s t ≤ f) :
    W.flatTol f ≤ rawTheta (W.S.k (max s t)) ∧ W.badTol f ≤ rawTheta (W.S.k (max s t)) :=
  W.tol_budget rawNeed ((W.window_tier hst hl).trans (by omega)) (hE _) (hr _)

/-- An explicit, target-independent error envelope for the normalized count. -/
def rawError (j : ℕ) : ℝ := 1/((j:ℝ)+1) + 2/((W.S.k j:ℝ)+2)

lemma tendsto_rawError : Tendsto W.rawError atTop (𝓝 0) := by
  have h := (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).const_div_atTop 1
  have g := (tendsto_atTop_add_const_right atTop (2:ℝ) (tendsto_natCast_atTop_atTop.comp W.S.W.divergent)).const_div_atTop 2
  change Tendsto (fun j : ℕ ↦ 1/((j:ℝ)+1) + 2/((W.S.W.k j:ℝ)+2)) atTop (𝓝 0)
  simpa only [Function.comp_apply,add_zero] using h.add g

include hE hr in
lemma cyclicRaw_error : ∀ᶠ j in atTop, ∀ s t n : ℕ, max s t=j → Adj s t →
    |densityInv W.S s t * cyclicRaw W.lay s t n / W.S.B j - 1| ≤ W.rawError j := by
  filter_upwards [W.eventually_rowLen] with j hj s t n e hst
  subst j; let j := max s t; let k := W.S.k j
  let v : ℝ := 1/((k:ℝ)+2); let u : ℝ := 1/(W.midWidth s t:ℝ); let a : ℝ := 1/((j:ℝ)+1)
  have ht : u ≤ a := one_div_le_one_div_of_le (by dsimp [j]; positivity) (by exact_mod_cast W.midWidth_ge_succ hst)
  have ha : a ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hc := W.cyclicRaw_bounds (n := n) hst (rawTheta_nonneg k) (rawTheta_le_one k)
    (fun f hl _ ↦ (W.window_tol hE hr hst f hl).1)
  obtain ⟨lp,up⟩ := raw_power_bounds (hj s t rfl hst)
  have L : (1-u)*(1-v) ≤ _ := (mul_le_mul_of_nonneg_left lp (sub_nonneg.mpr (ht.trans ha))).trans hc.1
  have H : _ ≤ (1+u)*(1+v) := hc.2.trans (mul_le_mul_of_nonneg_left up (by positivity))
  have hmul := mul_le_mul_of_nonneg_right (ht.trans ha) hv
  have err : W.rawError j = a+2*v := by dsimp only [rawError,a,v,k]; ring
  rw [show W.rawError (max s t) = _ from err]; apply abs_le.mpr
  constructor <;> linarith only [L,H,ht,hmul,mul_nonneg hu hv,hv]

lemma tag_period (j : ℕ) : W.S.U j ∣ W.S.B j :=
  (W.S.tiered_U_dvd_near (t := j) (Nat.sub_le j 1)).trans (W.S.B_dvd_B (Nat.sub_le ..))

include hE hr in
/-- All full-block hypotheses for the smooth near-mean transfer are discharged. -/
theorem fullFlat : FullFlat W.S W.lay := by
  apply fullFlat_of_cyclic W.aligned (Eventually.of_forall W.tag_period)
  intro ε hε
  filter_upwards [W.cyclicRaw_error hE hr,W.tendsto_rawError.eventually_lt_const hε] with j h g s t n e hst
  exact (h s t n e hst).trans g.le

include hE hr in
theorem tendsto_independentNear : Tendsto (fun n : ℕ ↦ independentNear W.S 32 W.lay n / Real.log n) atTop (𝓝 1) :=
  NearMean.tendsto_independentNear W.aligned (by decide) (W.fullFlat hE hr)

include hE hr in
theorem tendsto_ordered_near : Tendsto (fun n : ℕ ↦ (∑ z ∈ nearEdges W.lay n,
    (W.S.keyProb 32 W.lay (W.lay.key z.1):ℝ)*W.S.keyProb 32 W.lay (W.lay.key z.2)) / Real.log n) atTop (𝓝 1) :=
  NearMean.tendsto_ordered_near W.aligned (by decide) (W.fullFlat hE hr)

/-- The endpoint-only exceptional event on actual (not clipped or cyclic) digits. -/
def badAt (n d x : ℕ) : Prop := BadFirst W.fam d (digit W.lay.K d n) (digit W.lay.M d n)
  (digit W.lay.K d x) (digit W.lay.M d x)

lemma rows_bad_iff {s t n d x : ℕ} (hd : d < max s t+1) :
    rows W.lay (W.badRow s n d) (gateRow W.lay t) (max s t) n x ↔ gates W.lay s t n x ∧ W.badAt n d x := by
  rw [gates_iff_rows W.aligned]; constructor
  · intro h; exact ⟨fun f hf ↦ ⟨(h f hf).1.1,(h f hf).2⟩,(h d hd).1.2 rfl⟩
  · rintro ⟨h,hb⟩ f hf; exact ⟨⟨(h f hf).1,fun e ↦ e ▸ hb⟩,(h f hf).2⟩

include hE hr in
/-- The paid normalized exceptional cyclic bound, before any weights. -/
theorem cyclicBadFirst_paid_le : ∀ᶠ j in atTop, ∀ s t n d : ℕ, max s t=j → Adj s t → W.Active s d → W.Active t d →
    densityInv W.S s t * W.cyclicBadFirst s t n d / W.S.B j ≤ 4*W.badTol d := by
  filter_upwards [W.eventually_rowLen] with j hj s t n d e hst hs ht
  subst j; let j := max s t; let k := W.S.k j
  have hc := W.cyclicBadFirst_le (n := n) hst (rawTheta_nonneg k) (rawTheta_le_one k)
    (fun f hl _ ↦ (W.window_tol hE hr hst f hl).1) hs ht
  have h₁ : 1+1/(W.midWidth s t:ℝ) ≤ 2 := by
    have h : (1:ℝ) ≤ W.midWidth s t := by exact_mod_cast W.midWidth_pos hst
    linarith [div_le_one_of_le₀ h (Nat.cast_nonneg _)]
  have h₂ : (1+rawTheta k)^W.rowLen s t ≤ 2 := (raw_power_bounds (hj s t rfl hst)).2.trans (by
    change 1+1/((k:ℝ)+2) ≤ 2
    have : (1:ℝ)/(k+2) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1:ℝ) ≤ k+2) (by positivity)
    linarith)
  have hb : (1+1/(W.midWidth s t:ℝ))*(1+rawTheta k)^W.rowLen s t ≤ 4 :=
    (mul_le_mul h₁ h₂ (pow_nonneg (by linarith [rawTheta_nonneg k]) _) (by norm_num)).trans_eq (by norm_num)
  exact hc.trans (mul_le_mul_of_nonneg_right hb (W.badTol_nonneg _))

include hE hr in
/-- Actual weighted exceptional mass, including the incomplete block. No
smallness hypothesis on the exceptional density is needed by the transfer. -/
theorem weighted_badFirst_le : ∀ᶠ j in atTop, ∀ s t n d : ℕ, max s t=j → Adj s t → W.Active s d → W.Active t d →
    ∀ Q : ℕ → Prop, (∀ x ∈ slice W.lay s t n, Q x → gates W.lay s t n x ∧ W.badAt n d x) →
      weighted W.S 32 W.lay s t n Q ≤ 32*W.badTol d*Real.log n := by
  filter_upwards [W.cyclicBadFirst_paid_le hE hr,exceptional_cyclic_le W.aligned (by decide)] with j hc he s t n d e hst hs ht Q hQ
  subst j; let j := max s t
  apply (he s t n rfl hst (W.tag_period j) Q (W.badRow s n d) (gateRow W.lay t) (4*W.badTol d)
    (mul_nonneg (by norm_num) (W.badTol_nonneg _)) (fun x hx h ↦ (W.rows_bad_iff (hs.2.trans_le
      (Nat.succ_le_succ (le_max_left ..)))).2 (hQ x hx h))
    ((div_le_iff₀ (Nat.cast_pos.mpr (W.S.B_pos j))).1 (hc s t n d rfl hst hs ht))).trans_eq
  ring

/-- Swap the two endpoints on the *true* stage slice (the second endpoint is
natural subtraction). Product weights, including those of equal keys, agree. -/
lemma weighted_swap (s t n : ℕ) (Q : ℕ → Prop) : weighted W.S 32 W.lay s t n Q =
    weighted W.S 32 W.lay t s n (fun y ↦ Q (n-y)) := by
  classical
  have turn {a b x : ℕ} (h : x ∈ slice W.lay a b n) : n-x ∈ slice W.lay b a n := by
    obtain ⟨hn,ha,hb⟩ := mem_slice.mp h
    exact mem_slice.mpr ⟨Nat.sub_le ..,hb,by simpa only [Nat.sub_sub_self hn] using ha⟩
  unfold weighted; apply sum_bij' (fun x _ ↦ n-x) (fun y _ ↦ n-y)
  · intro x hx; obtain ⟨hs,hq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨turn hs,by simpa only [Nat.sub_sub_self (mem_slice.mp hs).1] using hq⟩
  · intro y hy; obtain ⟨ht,hq⟩ := mem_filter.mp hy; exact mem_filter.mpr ⟨turn ht,hq⟩
  · intro x hx; exact Nat.sub_sub_self (mem_slice.mp (mem_filter.mp hx).1).1
  · intro y hy; exact Nat.sub_sub_self (mem_slice.mp (mem_filter.mp hy).1).1
  · intro x hx; unfold keyWeight; rw [Nat.sub_sub_self (mem_slice.mp (mem_filter.mp hx).1).1]; exact mul_comm ..

include hE hr in
/-- The reversed exceptional test, with the same constant and no assumption
about which endpoint is in the earlier shell. -/
theorem weighted_badSecond_le : ∀ᶠ j in atTop, ∀ s t n d : ℕ, max s t=j → Adj s t → W.Active s d → W.Active t d →
    ∀ Q : ℕ → Prop, (∀ x ∈ slice W.lay s t n, Q x → gates W.lay s t n x ∧ W.badAt n d (n-x)) →
      weighted W.S 32 W.lay s t n Q ≤ 32*W.badTol d*Real.log n := by
  filter_upwards [W.weighted_badFirst_le hE hr] with j h s t n d e hst hs ht Q hQ
  rw [W.weighted_swap]; apply h t s n d ((max_comm ..).trans e) ⟨hst.2,hst.1⟩ ht hs
  intro y hy hq; obtain ⟨hn,hat,has⟩ := mem_slice.mp hy
  have ey := Nat.sub_sub_self hn
  obtain ⟨⟨h₁,h₂⟩,hb⟩ := hQ (n-y) (mem_slice.mpr ⟨Nat.sub_le ..,has,by simpa only [ey] using hat⟩) hq
  exact ⟨⟨by simpa only [ey] using h₂,h₁⟩,by simpa only [ey] using hb⟩

end Design
end Erdos66.Assembly
