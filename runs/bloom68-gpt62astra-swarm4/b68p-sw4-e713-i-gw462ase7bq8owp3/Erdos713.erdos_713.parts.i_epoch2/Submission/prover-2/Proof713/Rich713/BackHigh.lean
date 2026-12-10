import Submission.Proof713.Rich713.High
import Submission.Proof713.AliasUI
import Submission.Proof713.Rich713.BackClipBounds

/-! # Sharp clipping at the critical density

`critical_clip` uses a **single** `Seq.clip` on each original graph; its output has the
original vertex set and is pointwise `H`-free, even for an eventually-free input.  The
coarse diagonal clip is used only to prove concentration of the *raw* degrees in `L¹`.
There is no assumption of a raw degree cap, codegree bound, UI, or rate of convergence. -/

open SimpleGraph Finset Filter Topology Erdos713.Seq
open scoped Classical
noncomputable section
namespace Erdos713.BackHigh

variable {n : ℕ → ℕ} (G : (k : ℕ) → SimpleGraph (Fin (n k)))

/-- A fixed cap on the original degrees gives negligible ordered excess above two;
no density assumption is needed. -/
theorem fixed_clip_rare (hn : Tendsto n atTop atTop) (hf : ∀ᶠ k in atTop, Alias.H.Free (G k))
    {M : ℝ} (hM : 0 < M) :
    Rare (n := n) (fun k => exc (clip (G k) (M * Real.sqrt (n k))) 2) 2 :=
  Rich.rare_exc_two AliasUI.uniform_integrability hM _ hn
    (hf.mono fun _ h => clip_free _ _ h)
    (.of_forall fun _ => clip_cap _ (by positivity))

/-- A growing integer accuracy index valid eventually at the unaltered sequence index. -/
private lemma diagonal (P : ℕ → ℕ → Prop) (h : ∀ t, ∀ᶠ k in atTop, P t k) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ k in atTop, P (j k) k := by
  classical
  let j k := Nat.findGreatest (fun t => P t k) k
  refine ⟨j, tendsto_atTop.2 (fun b => ?_), ?_⟩
  · filter_upwards [eventually_ge_atTop b, h b] with k hk hp using Nat.le_findGreatest hk hp
  · filter_upwards [h 0] with k hk using Nat.findGreatest_spec (P := fun t => P t k) (Nat.zero_le k) hk

/-- Coarse clipping preserves *any* limiting density and makes `B₂` rare.  Here the
multipliers tend to infinity, so this is not yet the sharp maximum-degree assertion. -/
theorem exists_coarse_clip (hn : Tendsto n atTop atTop) (hf : ∀ᶠ k in atTop, Alias.H.Free (G k))
    {a : ℝ} (hd : Tendsto (fun k => density (G k)) atTop (𝓝 a)) :
    ∃ M : ℕ → ℝ, Tendsto M atTop atTop ∧ (∀ k, 0 < M k) ∧
      Tendsto (fun k => density (clip (G k) (M k * Real.sqrt (n k)))) atTop (𝓝 a) ∧
      Rare (n := n) (fun k => exc (clip (G k) (M k * Real.sqrt (n k))) 2) 2 := by
  let u (t : ℕ) : ℝ := (t+1 : ℕ)
  have hu t : 0 < u t := by dsimp [u]; positivity
  let P (t k : ℕ) := (exc (clip (G k) (u t * Real.sqrt (n k))) 2 : ℝ) / (n k : ℝ)^2 ≤ 1 / u t
  have hP (t) : ∀ᶠ k in atTop, P t k := by
    have h := fixed_clip_rare G hn hf (hu t)
    exact ((tendsto_order.1 h).2 _ (one_div_pos.mpr (hu t))).mono fun _ hk => hk.le
  obtain ⟨j,hj,hgood⟩ := diagonal P hP
  let M k := u (j k)
  let A k := clip (G k) (M k * Real.sqrt (n k))
  have hM : Tendsto M atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hj)
  have hp : ∀ᶠ k in atTop, 0 < (n k : ℝ) := hn.eventually (eventually_gt_atTop 0) |>.mono
    fun _ hk => Nat.cast_pos.mpr hk
  have hl : Tendsto (fun k => density (G k) - density (A k)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun k => sub_nonneg.mpr (density_mono (clip_le ..))) _
      (tendsto_const_nhds (x := 2 * (AliasUI.momentConstant : ℝ)) |>.div_atTop hM)
    filter_upwards [hf, hp] with k hfree hpos
    apply coarse_loss _ hpos (hu (j k)); exact_mod_cast AliasUI.sqdeg_bound (G k) hfree
  refine ⟨M,hM,fun k => hu (j k), ?_, ?_⟩
  · simpa only [sub_zero, sub_sub_cancel] using hd.sub hl
  · exact squeeze_zero' (.of_forall (fun _ => by positivity)) hgood
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hM)

private theorem dev_zero_of_rare (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun k => density (G k)) atTop (𝓝 (Real.sqrt 2)))
    (he : Rare (n := n) (fun k => exc (G k) 2) 2) :
    Tendsto (fun k => dev (G k)) atTop (𝓝 0) := by
  have hq : Tendsto (fun k => Real.sqrt (n k)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hu : Tendsto (fun k => 2 + density (G k) / Real.sqrt (n k) + (exc (G k) 2 : ℝ)/(n k : ℝ)^2 -
      2 * Real.sqrt 2 * density (G k) + (Real.sqrt 2)^2) atTop (𝓝 0) := by
    convert (((tendsto_const_nhds (x := (2:ℝ))).add (hd.div_atTop hq) |>.add he).sub
      (hd.const_mul (2*Real.sqrt 2))).add_const ((Real.sqrt 2)^2) using 1
    congr 1
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hv : Tendsto (fun k => var₂ (G k)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun k => by unfold var₂; positivity) _ hu
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with k hk using var_le _ (Nat.cast_pos.mpr hk)
  exact squeeze_zero' (.of_forall fun k => dev_nonneg _) (.of_forall fun k => dev_le_sqrt_var _)
    (by simpa using hv.sqrt)

/-- Even before clipping, the *average absolute* deviation of `degree/√n` from `√2`
tends to zero. No raw second-moment convergence is claimed. -/
theorem critical_raw_degrees (hn : Tendsto n atTop atTop) (hf : ∀ᶠ k in atTop, Alias.H.Free (G k))
    (hd : Tendsto (fun k => density (G k)) atTop (𝓝 (Real.sqrt 2))) :
    Tendsto (fun k => dev (G k)) atTop (𝓝 0) := by
  obtain ⟨M,_,_,hdA,heA⟩ := exists_coarse_clip G hn hf hd
  let A k := clip (G k) (M k * Real.sqrt (n k))
  have hu := (hd.sub hdA).add (dev_zero_of_rare A hn hdA heA)
  exact squeeze_zero' (.of_forall fun k => dev_nonneg _) (.of_forall fun k => dev_transfer (clip_le ..))
    (by simpa only [sub_self, zero_add] using hu)

/-- In particular *every* fixed cap strictly above `√2` preserves the exact critical density. -/
theorem critical_fixed_density (hn : Tendsto n atTop atTop) (hf : ∀ᶠ k in atTop, Alias.H.Free (G k))
    (hd : Tendsto (fun k => density (G k)) atTop (𝓝 (Real.sqrt 2))) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k => density (clip (G k) ((Real.sqrt 2 + δ) * Real.sqrt (n k)))) atTop (𝓝 (Real.sqrt 2)) := by
  have hv := critical_raw_degrees G hn hf hd
  let A k := clip (G k) ((Real.sqrt 2 + δ) * Real.sqrt (n k))
  have hl : Tendsto (fun k => density (G k) - density (A k)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => sub_nonneg.mpr (density_mono (clip_le ..))) _
      (by simpa only [mul_zero] using hv.const_mul (2 * (1 + Real.sqrt 2/δ)))
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with k hk using sharp_loss _ (Nat.cast_pos.mpr hk) hδ
  simpa only [sub_zero, sub_sub_cancel] using hd.sub hl

/-- Explicit positive tolerance for a *single original-degree clip*. -/
def slack {m : ℕ} (J : SimpleGraph (Fin m)) : ℝ := Real.sqrt (dev J) + 1 / ((m : ℝ) + 1)

private lemma slack_pos {m : ℕ} (J : SimpleGraph (Fin m)) : 0 < slack J := by
  unfold slack; positivity

private lemma slack_loss {m : ℕ} (J : SimpleGraph (Fin m)) (hm : 0 < (m : ℝ)) :
    density J - density (clip J ((Real.sqrt 2 + slack J) * Real.sqrt m)) ≤
      2 * (dev J + Real.sqrt 2 * Real.sqrt (dev J)) := by
  refine (sharp_loss J hm (slack_pos J)).trans ?_
  have hsmall : dev J ≤ Real.sqrt (dev J) * slack J := calc
    dev J = Real.sqrt (dev J) * Real.sqrt (dev J) := (Real.mul_self_sqrt (dev_nonneg J)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)
  have h : (Real.sqrt 2 / slack J) * dev J ≤ Real.sqrt 2 * Real.sqrt (dev J) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (slack_pos J), mul_assoc]
    exact mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)
  linarith only [h]

/-- The fallback threshold `0` isolates all vertices at any non-free initial index. -/
def multiplier {m : ℕ} (J : SimpleGraph (Fin m)) : ℝ :=
  if Alias.H.Free J then min 2 (Real.sqrt 2 + slack J) else 0

/-- The actual graph used at an index. This is not an induced graph on a smaller vertex type,
and is not the result of clipping degrees in a previously modified graph. -/
def criticalCore {m : ℕ} (J : SimpleGraph (Fin m)) : SimpleGraph (Fin m) :=
  clip J (multiplier J * Real.sqrt m)

lemma multiplier_nonneg {m : ℕ} (J : SimpleGraph (Fin m)) : 0 ≤ multiplier J := by
  unfold multiplier; split_ifs
  · exact le_min (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (slack_pos J).le)
  · rfl

lemma multiplier_le_two {m : ℕ} (J : SimpleGraph (Fin m)) : multiplier J ≤ 2 := by
  unfold multiplier; split_ifs
  · exact min_le_left ..
  · norm_num

lemma core_free {m : ℕ} (J : SimpleGraph (Fin m)) : Alias.H.Free (criticalCore J) := by
  by_cases h : Alias.H.Free J
  · exact clip_free _ _ h
  · simpa only [criticalCore, multiplier, if_neg h, zero_mul, clip_zero] using
      (alias_free_bot (V := Fin m))

lemma core_cap {m : ℕ} (J : SimpleGraph (Fin m)) (x : Fin m) :
    ((nbr (criticalCore J) x).card : ℝ) ≤ 2 * Real.sqrt m :=
  (clip_cap _ (mul_nonneg (multiplier_nonneg J) (Real.sqrt_nonneg _)) _).trans
    (mul_le_mul_of_nonneg_right (multiplier_le_two J) (Real.sqrt_nonneg _))

private lemma density_le_max_ratio {m : ℕ} (J : SimpleGraph (Fin m)) (hm : 0 < (m : ℝ)) :
    density J ≤ (J.maxDegree : ℝ) / Real.sqrt m := by
  rw [density_eq_mean, div_le_iff₀ hm]
  calc _ ≤ ∑ _x : Fin m, (J.maxDegree : ℝ) / Real.sqrt m := by
             apply sum_le_sum; intro x _; unfold z d; rw [nbr_card]
             gcongr; exact J.degree_le_maxDegree x
       _ = _ := by simp [mul_comm]

/-- The explicit original-degree clip has the sharp coefficient and cap.  Both are actual
limits, rather than just positivity of density or a one-sided bound on the maximum degree. -/
theorem critical_core_limits (hn : Tendsto n atTop atTop) (hf : ∀ᶠ k in atTop, Alias.H.Free (G k))
    (hd : Tendsto (fun k => density (G k)) atTop (𝓝 (Real.sqrt 2))) :
    Tendsto (fun k => multiplier (G k)) atTop (𝓝 (Real.sqrt 2)) ∧
    Tendsto (fun k => density (criticalCore (G k))) atTop (𝓝 (Real.sqrt 2)) ∧
    Rare (n := n) (fun k => exc (criticalCore (G k)) 2) 2 ∧
    Tendsto (fun k => ((criticalCore (G k)).maxDegree : ℝ) / Real.sqrt (n k)) atTop (𝓝 (Real.sqrt 2)) := by
  have hv := critical_raw_degrees G hn hf hd
  have hs : Tendsto (fun k => Real.sqrt (dev (G k))) atTop (𝓝 0) := by simpa using hv.sqrt
  have hr : Tendsto (fun k => 1 / ((n k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add_one] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ((tendsto_add_atTop_nat 1).comp hn)
  have ht : Tendsto (fun k => Real.sqrt 2 + slack (G k)) atTop (𝓝 (Real.sqrt 2)) := by
    simpa only [slack, add_zero] using (hs.add hr).const_add (Real.sqrt 2)
  have hr2 : Real.sqrt 2 < 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have heq : ∀ᶠ k in atTop, multiplier (G k) = Real.sqrt 2 + slack (G k) := by
    filter_upwards [hf, (tendsto_order.1 ht).2 2 hr2] with k h hlt
    simp only [multiplier, if_pos h, min_eq_right hlt.le]
  have hM := ht.congr' (heq.mono fun _ h => h.symm)
  have hg := hn.eventually (eventually_gt_atTop (0:ℕ))
  have hl : Tendsto (fun k => density (G k) - density (criticalCore (G k))) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => sub_nonneg.mpr (density_mono (clip_le ..))) _
      (by simpa only [mul_zero, add_zero] using (hv.add (hs.const_mul (Real.sqrt 2))).const_mul 2)
    filter_upwards [hg, heq] with k hk he
    simpa only [criticalCore, he] using slack_loss (G k) (Nat.cast_pos.mpr hk)
  have hC : Tendsto (fun k => density (criticalCore (G k))) atTop (𝓝 (Real.sqrt 2)) := by
    simpa only [sub_zero, sub_sub_cancel] using hd.sub hl
  refine ⟨hM, hC, Rich.rare_exc_two AliasUI.uniform_integrability (show 0 < (2:ℝ) by norm_num)
    _ hn (.of_forall fun _ => core_free _) (.of_forall fun _ x => core_cap _ x), ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hC hM
  · exact hg.mono fun k hk => density_le_max_ratio _ (Nat.cast_pos.mpr hk)
  · filter_upwards [hg] with k hk
    have hn' := Nat.cast_pos (α := ℝ) |>.mpr hk
    have : Nonempty (Fin (n k)) := ⟨⟨0,hk⟩⟩
    obtain ⟨x,hx⟩ := (criticalCore (G k)).exists_maximal_degree_vertex
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hn'), hx, ← nbr_card]
    exact clip_cap _ (mul_nonneg (multiplier_nonneg _) (Real.sqrt_nonneg _)) x

/-- Assembly endpoint: one clip on the original `Fin (n k)`, same-order and pointwise free,
with exact critical density, rare `B₂`, sharp maximum degree, and the low-branch degree cap. -/
theorem critical_clip (hn : Tendsto n atTop atTop) (hf : ∀ᶠ k in atTop, Alias.H.Free (G k))
    (hd : Tendsto (fun k => density (G k)) atTop (𝓝 (Real.sqrt 2))) :
    ∃ (M : ℕ → ℝ) (C : (k : ℕ) → SimpleGraph (Fin (n k))),
      (∀ k, C k = clip (G k) (M k * Real.sqrt (n k))) ∧ (∀ k, C k ≤ G k) ∧
      (∀ k, Alias.H.Free (C k)) ∧ Tendsto M atTop (𝓝 (Real.sqrt 2)) ∧
      Tendsto (fun k => density (C k)) atTop (𝓝 (Real.sqrt 2)) ∧
      Rare (n := n) (fun k => exc (C k) 2) 2 ∧
      Tendsto (fun k => ((C k).maxDegree : ℝ) / Real.sqrt (n k)) atTop (𝓝 (Real.sqrt 2)) ∧
      (∀ k x, ((nbr (C k) x).card : ℝ) ≤ 2 * Real.sqrt (n k)) := by
  obtain ⟨hM,hC,hB,hD⟩ := critical_core_limits G hn hf hd
  exact ⟨_, fun k => criticalCore (G k), fun _ => rfl, fun _ => clip_le .., fun _ => core_free _,
    hM, hC, hB, hD, fun _ x => core_cap _ x⟩

end Erdos713.BackHigh
